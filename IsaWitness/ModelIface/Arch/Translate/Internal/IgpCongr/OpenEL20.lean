/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.G2a
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.AbsTactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

namespace IsaWitness.Std.Translate.IgpCongr

/-- D875: `AArch64_S1TTWParamsEL20` commutes with `InGuardedPage` writes. -/
theorem s1ttwParamsEL20_wkeep (ss : SecurityState) (varange : VARange) :
    WKeep Register.InGuardedPage (AArch64_S1TTWParamsEL20 ss varange) := by
  apply (IgpKeep.iff _).1
  unfold AArch64_S1TTWParamsEL20
  write_keep_abs_tac IgpKeep IgpKeepAuto

end IsaWitness.Std.Translate.IgpCongr
