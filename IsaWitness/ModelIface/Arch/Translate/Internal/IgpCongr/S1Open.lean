/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.InHost
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Translation queries are unchanged by S1Translate's `InGuardedPage` write

`TranslationRegime` closes directly once `ev_known_inst` reuses `[hMF]` lemmas; the three long
`S1TTWParamsEL*` builders are taken from `OpenIgp` (D875).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option Elab.async false

namespace IsaWitness.Std.Translate.IgpCongr
#prop_gen ArmFull.Functions.TranslationRegime IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto

variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
include hIgp
theorem _root_.IgpKeepAuto.ArmFull.Functions.AArch64_S1TTWParamsEL10 :
    prop_stmt% @ArmFull.Functions.AArch64_S1TTWParamsEL10 @IgpKeep := by
  intro x0; exact (IgpKeep.iff _).2 (hIgp.s1ttwParamsEL10 x0)
theorem _root_.IgpKeepAuto.ArmFull.Functions.AArch64_S1TTWParamsEL20 :
    prop_stmt% @ArmFull.Functions.AArch64_S1TTWParamsEL20 @IgpKeep := by
  intro x0 x1; exact (IgpKeep.iff _).2 (hIgp.s1ttwParamsEL20 x0 x1)
theorem _root_.IgpKeepAuto.ArmFull.Functions.AArch64_S1TTWParamsEL2 :
    prop_stmt% @ArmFull.Functions.AArch64_S1TTWParamsEL2 @IgpKeep := by
  intro x0; exact (IgpKeep.iff _).2 (hIgp.s1ttwParamsEL2 x0)
end IsaWitness.Std.Translate.IgpCongr
