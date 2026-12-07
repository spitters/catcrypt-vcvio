/-
Copyright (c) 2026 CatCrypt Contributors. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: CatCrypt Contributors
-/
import CatCryptVCVio.GameLangTransfer
import CatCryptVCVio.ResponderSys

/-!
# Deprecated names of the `Realizes` to `Indist` rename

Each declaration whose name carried `Realizes`/`realizes` for indistinguishability of two
systems at a bound (`CatCrypt.Crypto.UCTransparent.Indist`) has a deprecated alias under its
former name. No module imports this file; files outside the build that still use the former
names import it.
-/

@[deprecated (since := "2026-12-07")]
alias CatCrypt.Crypto.VCVioBridge.ResponderSys.gap_iterateAgainst_le_of_realizes :=
  CatCrypt.Crypto.VCVioBridge.ResponderSys.gap_iterateAgainst_le_of_indist
@[deprecated (since := "2026-12-07")]
alias CatCrypt.GameLang.vcvGap_le_of_realizes :=
  CatCrypt.GameLang.vcvGap_le_of_indist
