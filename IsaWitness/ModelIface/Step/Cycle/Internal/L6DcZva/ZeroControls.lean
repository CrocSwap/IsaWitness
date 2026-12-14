/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.ZeroLoopV3T

/-! # D369/A26/D1144: `ZeroControls` — control-register bundle for `AArch64_DataMemZero` (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Bundled control-register premises for `AArch64_DataMemZero` V3 quietness. -/
structure ZeroControlRegs (r : Regs) : Prop where
  mte : featureAt r .FEAT_MTE2 = false
  tme : featureAt r .FEAT_TME = false

/-- Lift `ZeroControlRegs` directly into `dataMemZero_V3T` over arbitrary states `s` and `t`. -/
theorem zero_noDataV3_of_controls {s t : State} (hc : ZeroControlRegs s.regs)
    {regval va : BitVec 64} {acc : AccessDescriptor} {size : Int}
    (hk : acc.acctype = .AccessType_DCZero)
    (hAbortNoOk : ∀ va' f u1 u2, AArch64_Abort va' f u1 ≠ .ok () u2)
    (hWalk : ∀ (ad : AddressDescriptor) (m : State),
      AArch64_TranslateAddress va acc true size (bumpState 1677 s) = .ok ad m →
      m.regs = s.regs ∧ EventsPrefixZva (bumpState 1677 s) m ∧
        dataVATraceV3 (eventDelta (bumpState 1677 s) m) = [] ∧
        NoSveDataZva (bumpState 1677 s) m)
    (hr : AArch64_DataMemZero regval va acc size s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t :=
  dataMemZero_V3T regval va acc size hk s t hc.mte hc.tme hAbortNoOk hWalk hr

end IsaWitness.Std.Leak
