/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared.Eval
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem el20_ctl (vr : VARange) (s0 : State) (b : Bool) (hA : EvalTo
    (HaveAccessFlagUpdateExt ()) s0 b)
    (hD : EvalTo (HaveDirtyBitModifierExt ()) s0 b) :
    OkR (AArch64_S1TTWParamsEL20 .SS_NonSecure vr) s0 (fun a =>
      a.ee = _get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s0.regs) ∧
      a.ha = (if b then BitVec.slice (Register.TCR_EL2.get s0.regs) (Sail.Int.toNatChecked
        (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s0.regs) == 0#1 then 21 else 39)) 1 else
            0#1) ∧
      a.hd = (if b then BitVec.slice (Register.TCR_EL2.get s0.regs) (Sail.Int.toNatChecked
        (if _get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s0.regs) == 0#1 then 22 else 40)) 1 else
            0#1)) := by
  unfold AArch64_S1TTWParamsEL20
  okr_tac


end IsaWitness.Std.ArchFacts
