/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
module

public import CatCryptVCVio.GameLang
public import CatCryptVCVio.Relational
public import CatCryptCore.GameLang.Eagerize
public import VCVio.ProgramLogic.Relational.Basic

/-!
# Game-language hops as VCVio statements

A hop of the game language is a realization
`Realizes (G.game ρ enc).sys (G'.game ρ enc).sys bound` between the reactive systems of two
games. This module states its VCVio form. A game becomes a stateful query implementation of the
calls `cvSpec I` over the draws `sampleSpec S` (`Pkg.sysImpl`, `Pkg.vcvRun`), the draws carry the
answer measures of their distributions (`sampleAnswerMeasure`), and an adversary is a VCVio
computation `OracleComp (cvSpec I) Bool`.

## Main definitions

* `cvSpec I` — the calls of an interface answered by the outputs `CvOut I`
* `sampleAnswerMeasure` — the measure semantics of the draws of a body
* `Pkg.sysImpl` — a package as a query implementation of `cvSpec I` over the configurations of
  its game, refusing blocked calls as `CvGame.sys` does
* `Pkg.vcvRun` — the VCVio game of an adversary against a game
* `advStrat` — a VCVio adversary as an environment of the reactive system
* `Pkg.RepresentedBy` — a VCVio handler whose games against every adversary have the acceptance
  probability of a game of the language

## Main results

* `prTrue_view_eq_vcvRun` — the acceptance probability of `advStrat A n` against the system of a
  game is the mass at `true` of `Pkg.vcvRun`
* `vcvGap_le_of_realizes` — a hop bounds the VCVio gap of every adversary
* `Pkg.representedBy_of_step` — a state relation kept by each call, as VCVio relational
  triples, gives `Pkg.RepresentedBy`
* `vcvGap_le_of_representedBy` — a hop between the games of two represented handlers bounds the
  gap of the handlers
* `vcvGap_eq_zero_of_eagerize` — the VCVio form of `eagerize_sound`
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace CatCrypt.GameLang

open PFunctor OracleSpec OracleComp CatCrypt.Core CatCrypt.Crypto CatCrypt.Crypto.CryptoVerifLogic
open CatCrypt.Crypto.UCTransparent CatCrypt.Crypto.UCConcrete CatCrypt.Crypto.VCVioBridge
open CatCrypt.Relational OracleComp.ProgramLogic.Relational
open scoped ENNReal

variable {S : CvSig} {Imp : ImpSig S} {I : CvIface}

/-! ## Games as VCVio query implementations -/

/-- The calls of an interface as an oracle specification: a call is answered by its output. -/
abbrev cvSpec (I : CvIface) : OracleSpec (CvCall I) := CvCall I →ₒ CvOut I

/-- The measure semantics of the draws of a body: a draw is answered from its distribution. -/
instance sampleAnswerMeasure : OracleSpec.AnswerMeasure (sampleSpec S) :=
  @PFunctor.AnswerMeasure.mk (sampleSpec S).toPFunctor (fun _ => ⊤)
    (fun d => @PMF.toMeasure _ ⊤ (Draw.dist d))
    (fun d => @PMF.toMeasure.isProbabilityMeasure _ ⊤ (Draw.dist d))

/-- A package as a query implementation of `cvSpec I` over the configurations of its game: a
blocked call is refused, and an answered call runs `Pkg.toQueryImpl` and moves the configuration
as `CvGame.ans` does. -/
def Pkg.sysImpl (ρ : ParamVal) (enc : ExportEnc S I) (P : Pkg S Imp I) :
    QueryImpl (cvSpec I) (StateT (CvConf (P.den ρ enc).skel) (OracleComp (langSpec S Imp))) where
  toFun a c :=
    if (P.den ρ enc).skel.blocked c a then pure ((none, []), c)
    else (fun r => Prod.swap ((P.den ρ enc).skel.ans c a (r.2, r.1.1, r.1.2))) <$>
      (P.toQueryImpl ρ enc a).run c.st

/-- The specification of a game has no imported call: its computations are computations over
the draws. -/
def closeImp : QueryImpl (langSpec S (ImpSig.empty S)) (OracleComp (sampleSpec S)) where
  toFun
    | .inl d => liftM ((sampleSpec S).query d)
    | .inr q => q.elim

/-- The VCVio game of the adversary `A` against the game `G`: `A` simulated by `Pkg.sysImpl`
from the initial configuration, as a computation over the draws. -/
def Pkg.vcvRun (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)
    (A : OracleComp (cvSpec I) Bool) : OracleComp (sampleSpec S) Bool :=
  simulateQ closeImp ((simulateQ (G.sysImpl ρ enc) A).run' (G.den ρ enc).skel.sys.init)

/-- A VCVio adversary as an environment of `n` activations from the empty heap: its state is
the remaining computation, it issues the query at the root and continues with the answer, and a
finished adversary issues the default call and ignores the answer. -/
def advStrat [Inhabited (CvCall I)] (A : OracleComp (cvSpec I) Bool) (n : ℕ) :
    Env (Strat (OracleComp (cvSpec I) Bool) (CvCall I) (CvOut I))
      (OracleComp (cvSpec I) Bool) where
  input :=
    { rounds := n
      init := A
      next := fun z => SPComp.pure (z, match z with | .pure _ => default | .liftBind t _ => t)
      obs := fun z o => SPComp.pure (match z with | .pure b => .pure b | .liftBind _ k => k o)
      next_noFail := fun _ => SPComp.pure_noFail _
      obs_noFail := fun _ _ => SPComp.pure_noFail _ }
  heap := CatCrypt.Core.Heap.empty
  dist := fun z => SPComp.pure (match z with | .pure b => b | .liftBind _ _ => false)

/-! ## Measure semantics of the draws as probability mass functions -/

/-- The draws of a computation answered by their distributions, in `PMF`. -/
def drawImpl : QueryImpl (sampleSpec S) PMF where
  toFun d := Draw.dist d

/-- A computation over the draws of a body without imports, in `PMF`. -/
def langImpl : QueryImpl (langSpec S (ImpSig.empty S)) PMF where
  toFun
    | .inl d => Draw.dist d
    | .inr q => q.elim

/-- The `PMF` semantics of a computation over the draws. -/
def semPMF {α : Type} (x : OracleComp (sampleSpec S) α) : PMF α := simulateQ drawImpl x

/-- The semantics of a computation over the draws and no imports factors through `closeImp`. -/
theorem simulateQ_langImpl_eq {α : Type} (y : OracleComp (langSpec S (ImpSig.empty S)) α) :
    simulateQ langImpl y = semPMF (simulateQ closeImp y) := by
  rw [semPMF, ← QueryImpl.simulateQ_compose]
  refine congrArg (simulateQ · y) (QueryImpl.ext fun t => ?_)
  cases t with
  | inl d =>
    simp only [QueryImpl.compose, closeImp, langImpl, drawImpl, simulateQ_spec_query]
    simp
    rfl
  | inr q => exact q.elim

/-- The integral of a function against the measure of a `PMF` on a discrete measurable space is
the weighted sum of its values. -/
theorem lintegral_toMeasure_eq_tsum {β : Type} [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (p : PMF β) (f : β → ℝ≥0∞) : ∫⁻ b, f b ∂p.toMeasure = ∑' b, p b * f b := by
  have hp : p.toMeasure =
      MeasureTheory.Measure.sum fun b => p b • MeasureTheory.Measure.dirac b := by
    ext s hs
    rw [PMF.toMeasure_apply _ hs, MeasureTheory.Measure.sum_apply _ hs]
    simp only [smul_apply, MeasureTheory.Measure.dirac_apply' _ hs, smul_eq_mul]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ s <;> simp [hx]
  rw [hp, MeasureTheory.lintegral_sum_measure]
  simp only [MeasureTheory.lintegral_smul_measure]
  refine tsum_congr fun b => ?_
  rw [MeasureTheory.lintegral_dirac' _ (Measurable.of_discrete), smul_eq_mul]

/-- VCVio's measure semantics of a computation over the draws is the measure of its `PMF`
semantics. -/
theorem evalDist_eq_toMeasure {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (x : OracleComp (sampleSpec S) α) : 𝒟[x] = (semPMF x).toMeasure := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    rw [evalDist_pure]
    exact (PMF.toMeasure_pure a).symm
  | query_bind t k ih =>
    let : MeasurableSpace ((sampleSpec S).Range t) := ⊤
    simp only [semPMF, simulateQ_bind, simulateQ_spec_query]
    rw [evalDist_bind_of_discrete, evalDist_liftM_query, MeasureTheory.trim_eq_self]
    simp_rw [ih]
    simp only [semPMF]
    ext s hs
    change _ = (PMF.bind (drawImpl t) fun x => simulateQ drawImpl (k x)).toMeasure s
    rw [PMF.toMeasure_bind_apply _ _ _ hs, MeasureTheory.Measure.bind_apply hs
      (measurable_from_top.aemeasurable)]
    have : DiscreteMeasurableSpace ((sampleSpec S).Range t) := ⟨fun _ => trivial⟩
    exact lintegral_toMeasure_eq_tsum (drawImpl t) fun a => (simulateQ drawImpl (k a)).toMeasure s

/-- The mass at `true` of VCVio's measure semantics of a computation over the draws is its
`PMF` semantics at `true`. -/
theorem evalDist_apply_true_eq_semPMF (x : OracleComp (sampleSpec S) Bool) :
    𝒟[x] {true} = semPMF x true := by
  have h := evalDist_eq_toMeasure x
  rw [h, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- The query implementation of the body in `StateT Unit PMF` is the `PMF` semantics. -/
theorem simulateQ_vcvImpl_run {α : Type} (y : OracleComp (langSpec S (ImpSig.empty S)) α) :
    (simulateQ (vcvImpl (noOracle Unit)) y).run () =
      (fun a => (a, ())) <$> simulateQ langImpl y := by
  induction y using OracleComp.inductionOn with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, PMF.monad_map_eq_map]
    exact (PMF.pure_map (fun a => (a, ())) a).symm
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with d | q
    · simp only [vcvImpl, langImpl, StateT.run, PMF.monad_map_eq_map]
      change PMF.bind (PMF.bind d.dist fun v => PMF.pure (v, ()))
          (fun p => (simulateQ (vcvImpl (noOracle Unit)) (k p.1)).run p.2) =
        PMF.map (fun a => (a, ())) (PMF.bind d.dist fun x => simulateQ langImpl (k x))
      rw [PMF.bind_bind, PMF.map_bind]
      congr 1
      funext x
      rw [PMF.pure_bind]
      exact ih x
    · exact q.elim

/-! ## The step of a game as a VCVio query implementation -/

/-- A configuration of the skeleton of a game as a configuration of its system over the
oracle without queries. -/
def cmap (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I) (c : CvConf (G.den ρ enc).skel) :
    CvConf (G.game ρ enc) :=
  ⟨(c.st, ()), c.used, c.log, c.stopped⟩

/-- **Step agreement.** The step of the system of a game from a configuration is the lift of the
`PMF` semantics of the VCVio query implementation of the call. -/
theorem sys_step_cmap (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)
    (c : CvConf (G.den ρ enc).skel) (a : CvCall I) :
    (G.game ρ enc).sys.step (cmap ρ enc G c) a =
      liftPMF ((simulateQ langImpl ((G.sysImpl ρ enc a).run c)).map
        fun p => (cmap ρ enc G p.2, p.1)) := by
  by_cases hb : (G.den ρ enc).skel.blocked c a = true
  · have hb' : (G.game ρ enc).blocked (cmap ρ enc G c) a = true := hb
    rw [sys_step_blocked _ _ a hb']
    simp only [Pkg.sysImpl, hb, ↓reduceIte, StateT.run, simulateQ_pure]
    rw [liftPMF_pure]
    exact congrArg liftPMF
      (PMF.pure_map (fun p => (cmap ρ enc G p.2, p.1)) ((none, []), c)).symm
  · have hb : (G.den ρ enc).skel.blocked c a = false := by simpa using hb
    have hb' : (G.game ρ enc).blocked (cmap ρ enc G c) a = false := hb
    rw [pGame_step_unblocked _ a hb']
    simp only [Pkg.sysImpl, hb, Bool.false_eq_true, ↓reduceIte, StateT.run, simulateQ_map]
    congr 1
    have hrb := Pkg.run_body_eq_simulateQ ρ enc G (noOracle Unit) c.st a.1 a.2.1 a.2.2 ()
    erw [hrb]
    erw [simulateQ_vcvImpl_run]
    simp only [PMF.monad_map_eq_map]
    erw [PMF.map_comp, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    rfl

/-! ## The run of an adversary against a game -/

/-- One activation of `advStrat` against the system of a game: the call `t` is answered by the
step of the system, and the adversary continues with `K` of the output. -/
theorem loop_succ_cmap [Inhabited (CvCall I)] (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)
    (A : OracleComp (cvSpec I) Bool) (m n : ℕ) (z : OracleComp (cvSpec I) Bool)
    (c : CvConf (G.den ρ enc).skel) (f : Bool) (t : CvCall I)
    (K : CvOut I → OracleComp (cvSpec I) Bool)
    (hn : (advStrat A m).input.next z = SPComp.pure (z, t))
    (ho : ∀ o, (advStrat A m).input.obs z o = SPComp.pure (K o)) :
    loop (G.game ρ enc).sys (fun _ => false) (advStrat A m).input (n + 1) (z, cmap ρ enc G c, f) =
      SPComp.bind (liftPMF (simulateQ langImpl ((G.sysImpl ρ enc t).run c)))
        fun q => loop (G.game ρ enc).sys (fun _ => false) (advStrat A m).input n
          (K q.1, cmap ρ enc G q.2, f || false) := by
  rw [loop, hn, SPComp.pure_bind, sys_step_cmap, ← liftPMF_bind_pure, SPComp.bind_assoc]
  refine congrArg _ (funext fun q => ?_)
  simp only [SPComp.pure_bind, ho]

/-- Mapping the result of a sequence is mapping the result of each continuation. -/
theorem map_bind_comp {α β γ : Type} (g : β → γ) (X : SPComp α) (F : α → SPComp β) :
    SPComp.map g (SPComp.bind X F) = SPComp.bind X fun a => SPComp.map g (F a) := by
  simp only [SPComp.map, SPComp.bind_assoc]

/-- **Loop agreement.** From a configuration, `n` activations of `advStrat` against the system of
a game, for an adversary computation with at most `n` queries, leave the adversary state `pure b`
with the probability that the VCVio simulation returns `b`. -/
theorem map_fst_loop_eq [Inhabited (CvCall I)] (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)
    (A : OracleComp (cvSpec I) Bool) (m n : ℕ) :
    ∀ (z : OracleComp (cvSpec I) Bool) (c : CvConf (G.den ρ enc).skel) (f : Bool),
      IsTotalQueryBound z n →
      SPComp.map Prod.fst
          (loop (G.game ρ enc).sys (fun _ => false) (advStrat A m).input n
            (z, cmap ρ enc G c, f)) =
        liftPMF ((simulateQ langImpl ((simulateQ (G.sysImpl ρ enc) z).run c)).map
          fun p => (pure p.1 : OracleComp (cvSpec I) Bool)) := by
  induction n with
  | zero =>
    intro z c f hz
    obtain ⟨b, rfl⟩ := isTotalQueryBound_zero_iff.1 hz
    simp only [loop, SPComp.map, SPComp.pure_bind, simulateQ_pure, StateT.run_pure]
    erw [PMF.pure_map]
    exact liftPMF_pure _
  | succ n ih =>
    intro z c f hz
    induction z using OracleComp.inductionOn with
    | pure b =>
      rw [loop_succ_cmap ρ enc G A m n (pure b) c f default (fun _ => pure b) rfl (fun _ => rfl),
        map_bind_comp]
      have hb : IsTotalQueryBound (pure b : OracleComp (cvSpec I) Bool) n :=
        (isTotalQueryBound_zero_iff.2 ⟨b, rfl⟩).mono (Nat.zero_le n)
      refine Eq.trans (congrArg (SPComp.bind _)
        (funext fun (q : CvOut I × CvConf (G.den ρ enc).skel) =>
          ih (pure b) q.2 (f || false) hb)) ?_
      rw [liftPMF_bind_liftPMF]
      simp only [simulateQ_pure, StateT.run_pure]
      refine congrArg liftPMF ?_
      refine (congrArg (PMF.bind _)
        (funext fun (q : CvOut I × CvConf (G.den ρ enc).skel) =>
          PMF.pure_map (fun p : Bool × CvConf (G.den ρ enc).skel =>
            (pure p.1 : OracleComp (cvSpec I) Bool)) (b, q.2))).trans ?_
      refine (PMF.bind_const _ (PMF.pure (pure b))).trans ?_
      exact (PMF.pure_map (fun p : Bool × CvConf (G.den ρ enc).skel =>
        (pure p.1 : OracleComp (cvSpec I) Bool)) (b, c)).symm
    | query_bind t k _ =>
      have hk := isTotalQueryBound_query_bind_iff.1 hz
      rw [loop_succ_cmap ρ enc G A m n _ c f t k rfl (fun _ => rfl), map_bind_comp]
      refine Eq.trans (congrArg (SPComp.bind _)
        (funext fun (q : CvOut I × CvConf (G.den ρ enc).skel) =>
          ih (k q.1) q.2 (f || false) (hk.2 q.1))) ?_
      rw [liftPMF_bind_liftPMF]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      refine congrArg liftPMF ?_
      exact (PMF.map_bind _ _ _).symm

/-! ## A hop as a VCVio bound -/

/-- **Run agreement.** For an adversary with at most `n` queries, the acceptance probability of
`advStrat A n` against the system of the game `G` is the mass at `true` of the VCVio game. -/
theorem prTrue_view_eq_vcvRun [Inhabited (CvCall I)] (ρ : ParamVal) (enc : ExportEnc S I)
    (G : Game S I) (A : OracleComp (cvSpec I) Bool) (n : ℕ) (hA : IsTotalQueryBound A n) :
    prTrue (SPComp.bind (view (G.game ρ enc).sys (advStrat A n).input) (advStrat A n).dist)
      CatCrypt.Core.Heap.empty = 𝒟[G.vcvRun ρ enc A] {true} := by
  have hv := map_fst_loop_eq ρ enc G A n n A (G.den ρ enc).skel.sys.init false hA
  have hd : (advStrat A n).dist = fun z => SPComp.pure
      (match z with | .pure b => b | .liftBind _ _ => false) := rfl
  have hview : view (G.game ρ enc).sys (advStrat A n).input = liftPMF
      ((simulateQ langImpl ((simulateQ (G.sysImpl ρ enc) A).run
        (G.den ρ enc).skel.sys.init)).map fun p => (pure p.1 : OracleComp (cvSpec I) Bool)) :=
    hv
  rw [hview, hd, liftPMF_bind_pure, prTrue_liftPMF, evalDist_apply_true_eq_semPMF,
    Pkg.vcvRun, ← simulateQ_langImpl_eq, StateT.run'_eq, simulateQ_map, PMF.monad_map_eq_map,
    PMF.map_comp]
  rfl

/-- **A hop as a VCVio bound.** A realization between two games with bound `bound` bounds, for
every VCVio adversary with at most `n` queries, the gap of the masses at `true` of its two
games by `bound` at the environment `advStrat A n`. -/
theorem vcvGap_le_of_realizes [Inhabited (CvCall I)] (ρ : ParamVal) (enc : ExportEnc S I)
    (G G' : Game S I) (bound : CvBound I)
    (h : Realizes (G.game ρ enc).sys (G'.game ρ enc).sys bound)
    (A : OracleComp (cvSpec I) Bool) (n : ℕ) (hA : IsTotalQueryBound A n) :
    absDiff (𝒟[G.vcvRun ρ enc A] {true}) (𝒟[G'.vcvRun ρ enc A] {true}) ≤
      bound _ (advStrat A n) := by
  rw [← prTrue_view_eq_vcvRun ρ enc G A n hA, ← prTrue_view_eq_vcvRun ρ enc G' A n hA]
  exact h _ (advStrat A n)

/-! ## VCVio handlers represented by a game -/

/-- The VCVio handler `h` from the state `s₀` is represented by the game `G`: against every
adversary its game has the acceptance probability of the VCVio game of `G`. -/
def Pkg.RepresentedBy (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I) {ι σ : Type}
    {spec : OracleSpec.{0, 0} ι} [spec.AnswerMeasure]
    (h : QueryImpl (cvSpec I) (StateT σ (OracleComp spec))) (s₀ : σ) : Prop :=
  ∀ A : OracleComp (cvSpec I) Bool,
    𝒟[(simulateQ h A).run' s₀] {true} = 𝒟[G.vcvRun ρ enc A] {true}

/-- A stateful handler read through `closeImp`: each call is run from its state and the resulting
computation over the draws is the new answer. -/
def simImpl {ι σ : Type} {spec : OracleSpec.{0, 0} ι}
    (h : QueryImpl spec (StateT σ (OracleComp (langSpec S (ImpSig.empty S))))) :
    QueryImpl spec (StateT σ (OracleComp (sampleSpec S))) where
  toFun a := StateT.mk fun s => simulateQ closeImp ((h a).run s)

/-- Running a stateful simulation through `closeImp` is simulating by the handler read through
`closeImp`. -/
theorem simulateQ_run_simulateQ_eq {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    (h : QueryImpl spec (StateT σ (OracleComp (langSpec S (ImpSig.empty S)))))
    (oa : OracleComp spec α) (s : σ) :
    simulateQ closeImp ((simulateQ h oa).run s) = (simulateQ (simImpl h) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simImpl, StateT.run_mk]
    exact bind_congr fun z => ih z.1 z.2

/-- Two stateful simulations whose handlers keep a state relation with equal answers, as relational
triples, return equal outputs. The answer types need to be countable only. -/
theorem relTriple_simulateQ_run'_countable {ι₁ ι₂ ι : Type} {spec : OracleSpec.{0, 0} ι}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂} [spec₁.AnswerMeasure]
    [spec₂.AnswerMeasure] [∀ t, Countable (spec₁.Range t)] [∀ t, Countable (spec₂.Range t)]
    {σ₁ σ₂ α : Type} (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec₁)))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec₂))) (Rst : σ₁ → σ₂ → Prop)
    (himpl : ∀ (t : spec.Domain) (s₁ : σ₁) (s₂ : σ₂), Rst s₁ s₂ →
      RelTriple ((impl₁ t).run s₁) ((impl₂ t).run s₂) (fun p₁ p₂ => p₁.1 = p₂.1 ∧ Rst p₁.2 p₂.2))
    (oa : OracleComp spec α) (s₁ : σ₁) (s₂ : σ₂) (hs : Rst s₁ s₂) :
    RelTriple ((simulateQ impl₁ oa).run s₁) ((simulateQ impl₂ oa).run s₂)
      (fun p₁ p₂ => p₁.1 = p₂.1 ∧ Rst p₁.2 p₂.2) := by
  induction oa using OracleComp.inductionOn generalizing s₁ s₂ with
  | pure x => simpa using hs
  | query_bind t oa ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    exact relTriple_bind (himpl t s₁ s₂ hs) fun ⟨u₁, s₁'⟩ ⟨u₂, s₂'⟩ ⟨rfl, hs'⟩ => ih _ s₁' s₂' hs'

/-- **Representation from a state relation.** A relation between the states of a VCVio handler
and the configurations of a game that holds initially, and that each call keeps with equal
outputs as a VCVio relational triple, gives `Pkg.RepresentedBy`. -/
theorem Pkg.representedBy_of_step (ρ : ParamVal) (enc : ExportEnc S I) (G : Game S I)
    {ι σ : Type} {spec : OracleSpec.{0, 0} ι} [spec.AnswerMeasure]
    [∀ t, Countable (spec.Range t)] [∀ d : Draw S, Countable ((sampleSpec S).Range d)]
    (h : QueryImpl (cvSpec I) (StateT σ (OracleComp spec))) (s₀ : σ)
    (Rst : σ → CvConf (G.den ρ enc).skel → Prop) (h0 : Rst s₀ (G.den ρ enc).skel.sys.init)
    (hstep : ∀ a s c, Rst s c →
      RelTriple ((h a).run s) (simulateQ closeImp ((G.sysImpl ρ enc a).run c))
        (fun x y => x.1 = y.1 ∧ Rst x.2 y.2)) :
    G.RepresentedBy ρ enc h s₀ := by
  intro A
  have hrun : G.vcvRun ρ enc A = (simulateQ (simImpl (G.sysImpl ρ enc)) A).run'
      (G.den ρ enc).skel.sys.init := by
    unfold Pkg.vcvRun
    rw [StateT.run'_eq, StateT.run'_eq, simulateQ_map, simulateQ_run_simulateQ_eq]
  rw [hrun]
  have hr := relTriple_simulateQ_run'_countable h (simImpl (G.sysImpl ρ enc)) Rst hstep A s₀ _ h0
  have hr' : RelTriple ((simulateQ h A).run' s₀)
      ((simulateQ (simImpl (G.sysImpl ρ enc)) A).run' (G.den ρ enc).skel.sys.init)
      (EqRel Bool) := by
    simp only [StateT.run'_eq]
    exact relTriple_map (f := Prod.fst) (g := Prod.fst) (R := EqRel Bool)
      (relTriple_post_mono hr fun a b hab => hab.1)
  exact congrArg (fun μ => μ {true}) (evalDist_eq_of_relTriple_eqRel hr')

/-- **A hop between represented handlers.** If two VCVio handlers are represented by two games
and the games realize one another with bound `bound`, the gap of the handlers against every
adversary with at most `n` queries is at most `bound` at `advStrat A n`. -/
theorem vcvGap_le_of_representedBy [Inhabited (CvCall I)] (ρ : ParamVal) (enc : ExportEnc S I)
    (G G' : Game S I) (bound : CvBound I)
    (hGG' : Realizes (G.game ρ enc).sys (G'.game ρ enc).sys bound)
    {ι ι' σ σ' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'}
    [spec.AnswerMeasure] [spec'.AnswerMeasure]
    (h : QueryImpl (cvSpec I) (StateT σ (OracleComp spec))) (s₀ : σ)
    (h' : QueryImpl (cvSpec I) (StateT σ' (OracleComp spec'))) (s₀' : σ')
    (hr : G.RepresentedBy ρ enc h s₀) (hr' : G'.RepresentedBy ρ enc h' s₀')
    (A : OracleComp (cvSpec I) Bool) (n : ℕ) (hA : IsTotalQueryBound A n) :
    absDiff (𝒟[(simulateQ h A).run' s₀] {true}) (𝒟[(simulateQ h' A).run' s₀'] {true}) ≤
      bound _ (advStrat A n) := by
  rw [hr A, hr' A]
  exact vcvGap_le_of_realizes ρ enc G G' bound hGG' A n hA

/-! ## A worked use -/

/-- **Eagerization on the VCVio side.** When `eagerize σ G = some G'`, every VCVio adversary
accepts in the games of `G` and `G'` with the same probability. -/
theorem vcvGap_eq_zero_of_eagerize [Inhabited (CvCall I)] (ρ : ParamVal) (enc : ExportEnc S I)
    (henc : ∀ (o : I.Orc) (i i' : I.Idx o), enc.idx o i = [] → enc.idx o i' = [] → i = i')
    {σ : EagerSpec} {G G' : Game S I} (h : eagerize σ G = some G')
    (A : OracleComp (cvSpec I) Bool) (n : ℕ) (hA : IsTotalQueryBound A n) :
    absDiff (𝒟[G.vcvRun ρ enc A] {true}) (𝒟[G'.vcvRun ρ enc A] {true}) = 0 := by
  have h0 := vcvGap_le_of_realizes ρ enc G G' _ (eagerize_sound ρ enc henc h) A n hA
  exact le_antisymm h0 (by simp)

end CatCrypt.GameLang
