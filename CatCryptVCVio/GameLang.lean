/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptCore.GameLang.Denotation
public import CatCryptCore.Tactics.AutoBase
public import VCVio.OracleComp.SimSemantics.SimulateQ
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The game language as VCVio oracle computations

The bodies of the game language lower to the free monad `Prog S Imp` over the effects
`CvOp S Imp` (`CatCryptCore.GameLang.Denotation`). The reference handler `memH` interprets each
effect as an oracle program `OracleAdv` over the memory. This module gives the second handler,
`vcvH`, into VCVio: each effect is a computation of `StateT (HSt S) (OracleComp (langSpec S Imp))`
over the memory, whose draws are queries of `sampleSpec S` and whose imported calls are queries of
`impSpec Imp`. Running a program by `memH` against an import oracle `O` is simulating its VCVio
computation by `vcvImpl O`, which draws each sample from its distribution and answers each
imported call by `O`.

## Main definitions

* `Draw`, `Draw.Res`, `Draw.dist` — the draws of a body (a draw from the default distribution of
  a type, the draw of a `find`, the draw of a table lookup), their results and distributions
* `sampleSpec`, `impSpec`, `langSpec` — the oracle specifications of the draws, of the imported
  calls, and of both
* `vcvH` — the handler of the effects into `StateT (HSt S) (OracleComp (langSpec S Imp))`
* `Prog.toOracleComp` — a program handled by `vcvH`
* `vcvImpl O` — the query implementation in `StateT σ PMF` drawing from the distributions and
  answering imported calls by the stateful oracle `O`
* `exportSpec`, `Pkg.toQueryImpl` — the calls of an exported interface, and a package as a stateful
  VCVio query implementation of them
* `Prog.callCost`, `Prog.IsCallBound` — the number of imported calls of a program, counted on
  every path

## Main results

* `vcvH_agree`, `Prog.run_eq_simulateQ` — running a program under `memH` is simulating its VCVio
  computation by `vcvImpl O`
* `Pkg.run_body_eq_simulateQ` — the body of a package's denotation, run against `O`, is the
  VCVio query implementation of the package simulated by `vcvImpl O`
* `Prog.isQueryBoundP_toOracleComp` — a call bound of a program is VCVio's `IsQueryBoundP` of its
  computation on the imported queries
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace CatCrypt.GameLang

open PFunctor OracleSpec OracleComp CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic

variable {S : CvSig} {Imp : ImpSig S}

/-! ## Oracle specifications -/

variable (S) in
/-- The draws of a body: from the default distribution of a type, the draw of a `find` among
its satisfying candidates, and the draw of a table lookup among its matching entries, each given
by its distribution. -/
inductive Draw : Type
  /-- A draw from the default distribution of `t`. -/
  | sample (t : S.Ty)
  /-- The draw of a `find` from the distribution `μ`. -/
  | find (μ : PMF (Option (ℕ × List ℕ)))
  /-- The draw of a table lookup from the distribution `μ`. -/
  | get (μ : PMF (Option (List (Var × Val S))))

/-- The result type of a draw. -/
def Draw.Res : Draw S → Type
  | .sample t => S.Car t
  | .find _ => Option (ℕ × List ℕ)
  | .get _ => Option (List (Var × Val S))

/-- The distribution of a draw. -/
def Draw.dist : (d : Draw S) → PMF d.Res
  | .sample t => S.dist t
  | .find μ => μ
  | .get μ => μ

variable (S) in
/-- The oracle specification of the draws of a body. -/
def sampleSpec : OracleSpec (Draw S) := Draw.Res

variable (Imp) in
/-- The oracle specification of the imported calls: queries `Imp.Q` answered in `Imp.A`. -/
abbrev impSpec : OracleSpec Imp.Q := Imp.Q →ₒ Imp.A

variable (S Imp) in
/-- The oracle specification of a body: its draws and its imported calls. -/
abbrev langSpec : OracleSpec (Draw S ⊕ Imp.Q) := sampleSpec S + impSpec Imp

/-! ## The VCVio handler -/

/-- A query of the specification of a body, as a computation. -/
abbrev langQuery (t : Draw S ⊕ Imp.Q) : OracleComp (langSpec S Imp) ((langSpec S Imp) t) :=
  liftM ((langSpec S Imp).query t)

/-- **The VCVio handler.** Each effect of a body as a computation over the memory and the events
of the call: draws are queries of `sampleSpec S`, imported calls are queries of `impSpec Imp`, and
the other effects act on the state as `memH` does. -/
def vcvH (ρ : ParamVal) :
    (op : CvOp S Imp) → StateT (HSt S) (OracleComp (langSpec S Imp)) op.Res
  | .sample t, s => langQuery (.inl (.sample t)) >>= fun v => pure (v, s)
  | .read ms ι, s => pure (Exp.evalList (s.1.env ι) ms, s)
  | .write ĩ bs, s => pure ((), (s.1.write ĩ bs, s.2))
  | .setCell c v, s => pure ((), ({ s.1 with cell := Function.update s.1.cell c v }, s.2))
  | .event e vs, s => pure ((), (s.1, s.2 ++ [(e, vs)]))
  | .matchPat p v ι, s => pure (Pat.matchIn (s.1.env ι) p v, s)
  | .find q ι, s => langQuery (.inl (.find (q.dist ρ s.1 ι))) >>= fun r => pure (r, s)
  | .insert t vs, s =>
    pure ((), ({ s.1 with tbl := Function.update s.1.tbl t (s.1.tbl t ++ [vs]) }, s.2))
  | .get t ps c ι, s => langQuery (.inl (.get (getDist s.1 ι t ps c))) >>= fun r => pure (r, s)
  | .call q vs, s => langQuery (.inr (Imp.query q vs)) >>= fun a => pure (Imp.answer q a, s)

/-- **A program as a VCVio computation**: the program handled by `vcvH`. -/
def Prog.toOracleComp (ρ : ParamVal) {α : Type} (p : Prog S Imp α) :
    StateT (HSt S) (OracleComp (langSpec S Imp)) α :=
  FreeM.liftM (vcvH ρ) p

/-- Unfolding lemma of `Prog.toOracleComp` at a returned value. -/
@[simp] theorem Prog.toOracleComp_pure (ρ : ParamVal) {α : Type} (a : α) :
    Prog.toOracleComp ρ (.pure a : Prog S Imp α) = pure a := rfl

/-- Unfolding lemma of `Prog.toOracleComp` at an effect followed by a continuation. -/
@[simp] theorem Prog.toOracleComp_liftBind (ρ : ParamVal) {α : Type} (op : CvOp S Imp)
    (k : op.Res → Prog S Imp α) :
    Prog.toOracleComp ρ (.liftBind op k : Prog S Imp α) =
      vcvH ρ op >>= fun r => Prog.toOracleComp ρ (k r) := rfl

/-! ## Agreement with the memory handler -/

variable {σ : Type}

/-- The query implementation of a body in `StateT σ PMF`: a draw is sampled from its
distribution, an imported call `q` asks the stateful oracle `O`. -/
def vcvImpl (O : σ → Imp.Q → PMF (Imp.A × σ)) : QueryImpl (langSpec S Imp) (StateT σ PMF) where
  toFun
    | .inl d => fun s => (Draw.dist d).bind fun v => PMF.pure (v, s)
    | .inr q => fun s => O s q

/-- A draw from `μ` paired with the state `s`, then mapped by `g`, as a draw followed by the
monadic map. -/
theorem pmf_bind_pure_pair {α γ : Type} (μ : PMF α) (s : σ) (g : α × σ → γ) :
    (μ.bind fun b => PMF.pure (g (b, s))) =
      (μ.bind fun v => PMF.pure (v, s)) >>= fun x => pure (g x) := by
  simp [PMF.monad_map_eq_map, PMF.map_bind, PMF.pure_map]

/-- Each effect handled by `memH` and run against `O` is its `vcvH` computation simulated by
`vcvImpl O`. -/
theorem vcvH_agree (ρ : ParamVal) (O : σ → Imp.Q → PMF (Imp.A × σ)) (op : CvOp S Imp)
    (st : HSt S) (s : σ) :
    OracleAdv.run O (memH ρ op st) s = (simulateQ (vcvImpl O) ((vcvH ρ op).run st)).run s := by
  cases op <;>
    simp only [memH, OracleAdv.run_rand, OracleAdv.run_ret, OracleAdv.run_query, StateT.run,
      vcvH, add_apply_inl, add_apply_inr, langQuery, bind_pure_comp, simulateQ_map,
      simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, vcvImpl, Draw.dist,
      id_map, simulateQ_pure] <;>
    first
    | rfl
    | (simp only [Functor.map, StateT.map]
       exact pmf_bind_pure_pair _ _ fun x => ((x.1, st), x.2))

/-- **Agreement of the handlers.** Running a program under the memory handler `memH` against the
import oracle `O` is simulating its VCVio computation by `vcvImpl O`. -/
theorem Prog.run_eq_simulateQ (ρ : ParamVal) (O : σ → Imp.Q → PMF (Imp.A × σ)) {α : Type}
    (p : Prog S Imp α) (st : HSt S) (s : σ) :
    OracleAdv.run O (Prog.run (memH ρ) p st) s =
      (simulateQ (vcvImpl O) ((Prog.toOracleComp ρ p).run st)).run s := by
  induction p generalizing st s with
  | pure a => rfl
  | liftBind op k ih =>
    erw [Prog.run_liftBind, OracleAdv.run_bind, vcvH_agree, Prog.toOracleComp_liftBind,
      StateT.run_bind, simulateQ_bind, StateT.run_bind]
    exact congrArg _ (funext fun x => ih x.1.1 x.1.2 x.2)

/-! ## Packages as stateful query implementations -/

variable {I : CvIface}

/-- The export specification of an interface: the call `⟨o, i, a⟩` of the instance `i` of the
oracle `o` on the argument `a` is answered by the end of the call and the events it executed. -/
def exportSpec (I : CvIface) : OracleSpec (CvCall I) := fun a => CvRet (I.Res a.1) × List I.Ev

/-- **A package as a VCVio query implementation.** A call of an instance runs, from the state of
the denotation, the call program of the instance as a VCVio computation, decodes the result and
the events by `enc`, and moves the state as `Pkg.den` does; a call of an instance that is not
available yields. -/
def Pkg.toQueryImpl (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I) :
    QueryImpl (exportSpec I) (StateT (DenSt S) (OracleComp (langSpec S Imp))) where
  toFun
    | ⟨o, i, x⟩ => fun st =>
      match P.inst? ρ st.avail o (enc.idx o i) with
      | none => pure (((.yield : CvRet (I.Res o)), []), st)
      | some (ι, xs, b) =>
        (fun r => ((r.1.1.map (enc.res o), r.2.2.map fun ev => enc.ev ev.1 ev.2),
            st.after ι r.1.2 r.2.1)) <$>
          (Prog.toOracleComp ρ (P.callProg ρ st.started ι xs (enc.arg o x) b)).run (st.mem, [])

/-- Mapping a draw followed by a returned function of its result is mapping the draw by the
composite. -/
theorem pmf_map_bind_pure {α β γ : Type} (X : PMF α) (H : α → β) (G : β → γ) :
    PMF.map G (X >>= fun x => pure (H x)) = PMF.map (fun x => G (H x)) X := by
  simp [PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def]

/-- **Responder agreement.** The body of an instance in the denotation of a package, run against
the import oracle `O`, is the VCVio query implementation of the package at that call simulated by
`vcvImpl O`, with the state and the answer reordered. -/
theorem Pkg.run_body_eq_simulateQ (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I)
    (O : σ → Imp.Q → PMF (Imp.A × σ)) (st : DenSt S) (o : I.Orc) (i : I.Idx o) (x : I.Arg o)
    (s : σ) :
    OracleAdv.run O ((P.den ρ enc).body st o i x) s =
      ((simulateQ (vcvImpl O) ((P.toQueryImpl ρ enc ⟨o, i, x⟩).run st)).run s).map
        fun p => ((p.1.2, p.1.1.1, p.1.1.2), p.2) := by
  rcases h : P.inst? ρ st.avail o (enc.idx o i) with _ | ⟨ι, xs, b⟩
  · simp only [Pkg.den, Pkg.toQueryImpl, StateT.run, h, OracleAdv.run_ret, simulateQ_pure]
    simp only [StateT.pure, pure]
    rw [PMF.pure_map]
  · simp only [Pkg.den, Pkg.toQueryImpl, StateT.run, h]
    rw [run_bind_ret, Prog.run_eq_simulateQ, simulateQ_map]
    simp only [Functor.map, StateT.map]
    rw [pmf_map_bind_pure]
    rfl

/-! ## Query bounds -/

/-- The number of imported calls of an effect: `1` at a call, `0` otherwise. -/
def CvOp.callCost : CvOp S Imp → ℕ
  | .call .. => 1
  | _ => 0

/-- A program makes at most `n` imported calls on every path. -/
def Prog.IsCallBound {α : Type} (p : Prog S Imp α) (n : ℕ) : Prop :=
  FreeM.IsRollBound p n (fun op b => CvOp.callCost op ≤ b) (fun op b => b - CvOp.callCost op)

/-- **Query bound.** A program that makes at most `n` imported calls on every path is, from
every state, a VCVio computation with at most `n` queries of `impSpec Imp`. -/
theorem Prog.isQueryBoundP_toOracleComp (ρ : ParamVal) {α : Type} (p : Prog S Imp α) (n : ℕ)
    (h : p.IsCallBound n) (st : HSt S) :
    ((Prog.toOracleComp ρ p).run st).IsQueryBoundP (fun t => t.isRight = true) n := by
  induction p generalizing n st with
  | pure a => trivial
  | liftBind op k ih =>
    obtain ⟨hle, hk⟩ := h
    cases op <;>
      first
      | exact ih _ _ (hk _) _
      | exact ⟨Or.inl Bool.false_ne_true, fun u => ih _ _ (hk _) _⟩
      | exact ⟨Or.inr hle, fun u => ih _ _ (hk _) _⟩

/-- A larger budget of imported calls keeps a call bound. -/
theorem Prog.IsCallBound.mono {α : Type} {p : Prog S Imp α} {m n : ℕ} (h : p.IsCallBound m)
    (hmn : m ≤ n) : p.IsCallBound n :=
  FreeM.IsRollBound.mono_of_rel (· ≤ ·) (fun _ _ _ hb h => le_trans h hb)
    (fun _ _ _ hb _ => Nat.sub_le_sub_right hb _) h hmn

mutual

/-- The number of imported calls of a body on its longest path: a call counts `1`, a branch
counts its larger side. -/
def Body.calls : Body S Imp → ℕ
  | .ret .. | .yield | .abort _ => 0
  | .sample _ _ k | .assign _ _ k | .setCell _ _ k | .event _ _ k | .insert _ _ k => k.calls
  | .letPat _ _ k₁ k₂ | .ite _ k₁ k₂ | .get _ _ _ k₁ k₂ | .hybrid _ _ k₁ k₂ =>
    max k₁.calls k₂.calls
  | .find bs k => max bs.calls k.calls
  | .call _ _ _ k => k.calls + 1

/-- The largest number of imported calls of the bodies of the branches of a `find`. -/
def Branches.calls : Branches S Imp → ℕ
  | .nil => 0
  | .cons _ _ _ k rest => max k.calls rest.calls

end

mutual

/-- The lowering of a body makes at most `Body.calls` imported calls on every path. -/
theorem Body.isCallBound_lower (ρ : ParamVal) (ι : IdxEnv) :
    ∀ b : Body S Imp, (b.lower ρ ι).IsCallBound b.calls
  | .ret .. => ⟨Nat.zero_le _, fun _ => trivial⟩
  | .yield => trivial
  | .abort _ => ⟨Nat.zero_le _, fun _ => trivial⟩
  | .sample _ _ k => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => k.isCallBound_lower ρ ι⟩⟩
  | .assign _ _ k => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => k.isCallBound_lower ρ ι⟩⟩
  | .setCell _ _ k => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => k.isCallBound_lower ρ ι⟩⟩
  | .event _ _ k => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => k.isCallBound_lower ρ ι⟩⟩
  | .insert _ _ k => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => k.isCallBound_lower ρ ι⟩⟩
  | .letPat _ _ k₁ k₂ => by
    refine ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun r => ?_⟩⟩
    cases r with
    | some _ =>
      exact ⟨Nat.zero_le _, fun _ => (k₁.isCallBound_lower ρ ι).mono (le_max_left _ _)⟩
    | none => exact (k₂.isCallBound_lower ρ ι).mono (le_max_right _ _)
  | .ite _ k₁ k₂ => by
    refine ⟨Nat.zero_le _, fun _ => ?_⟩
    change Prog.IsCallBound (if _ then _ else _) _
    split
    · exact (k₁.isCallBound_lower ρ ι).mono (le_max_left _ _)
    · exact (k₂.isCallBound_lower ρ ι).mono (le_max_right _ _)
  | .get _ _ _ k₁ k₂ => by
    refine ⟨Nat.zero_le _, fun r => ?_⟩
    cases r with
    | some _ =>
      exact ⟨Nat.zero_le _, fun _ => (k₁.isCallBound_lower ρ ι).mono (le_max_left _ _)⟩
    | none => exact (k₂.isCallBound_lower ρ ι).mono (le_max_right _ _)
  | .hybrid _ _ k₁ k₂ => by
    change Prog.IsCallBound (if _ then _ else _) _
    split
    · exact (k₁.isCallBound_lower ρ ι).mono (le_max_left _ _)
    · exact (k₂.isCallBound_lower ρ ι).mono (le_max_right _ _)
  | .find bs k => by
    refine ⟨Nat.zero_le _, fun r => ?_⟩
    cases r with
    | some jv =>
      exact ⟨Nat.zero_le _, fun _ => (bs.isCallBound_lowerAt ρ ι jv.1).mono (le_max_left _ _)⟩
    | none => exact (k.isCallBound_lower ρ ι).mono (le_max_right _ _)
  | .call _ _ _ k =>
    ⟨Nat.zero_le _, fun _ => ⟨Nat.le_add_left _ _, fun _ =>
      ⟨Nat.zero_le _, fun _ => k.isCallBound_lower ρ ι⟩⟩⟩

/-- The body of each branch of a `find` makes at most `Branches.calls` imported calls on every
path. -/
theorem Branches.isCallBound_lowerAt (ρ : ParamVal) (ι : IdxEnv) :
    ∀ (bs : Branches S Imp) (j : ℕ), (Branches.lowerAt ρ ι bs j).IsCallBound bs.calls
  | .nil, _ => trivial
  | .cons _ _ _ k _, 0 => (k.isCallBound_lower ρ ι).mono (le_max_left _ _)
  | .cons _ _ _ _ rest, j + 1 => (rest.isCallBound_lowerAt ρ ι j).mono (le_max_right _ _)

end

/-- **Query bound of a body.** The VCVio computation of a lowered body makes, from every state,
at most `Body.calls` queries of `impSpec Imp`. -/
theorem Body.isQueryBoundP_lower (ρ : ParamVal) (ι : IdxEnv) (b : Body S Imp) (st : HSt S) :
    ((Prog.toOracleComp ρ (b.lower ρ ι)).run st).IsQueryBoundP (fun t => t.isRight = true)
      b.calls :=
  Prog.isQueryBoundP_toOracleComp ρ _ _ (b.isCallBound_lower ρ ι) st

end CatCrypt.GameLang
