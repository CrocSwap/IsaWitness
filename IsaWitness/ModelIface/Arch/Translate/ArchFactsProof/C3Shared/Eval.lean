/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Tac
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
public import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

/-!
# The two VA halves share the stage 1 walk controls

`AArch64_S1TTWParamsEL10` / `…EL20` compute `ee`, `ha`, `hd` from `SCTLR_ELx`, `TCR_ELx` (and
`HCR_EL2.E2H`) and
FEAT_HAFDBS only, in either VA half; the configurations `cfgAt` selects for two VAs of one state
therefore agree on
them, and on the regime, which does not depend on the VA.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate
    IsaWitness.Std.Translate.Proof

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

theorem hafdbs_eval (s0 : State) :
    EvalTo (HaveAccessFlagUpdateExt ()) s0
      ((Register.FeatureImpl.get s0.regs)[Sail.Int.toNatChecked (num_of_Feature
          Feature.FEAT_HAFDBS)]!) := by
  unfold HaveAccessFlagUpdateExt IsFeatureImplemented; eval_tac
theorem dbm_eval (s0 : State) :
    EvalTo (HaveDirtyBitModifierExt ()) s0
      ((Register.FeatureImpl.get s0.regs)[Sail.Int.toNatChecked (num_of_Feature
          Feature.FEAT_HAFDBS)]!) := by
  unfold HaveDirtyBitModifierExt IsFeatureImplemented; eval_tac


end IsaWitness.Std.ArchFacts
