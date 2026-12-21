/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3
public import IsaWitness.ModelIface.Step.Export.UserDcZvaA
import IsaWitness.Release.Export.SveV1.Step

/-! # User Lane L3B (`#99` `ZeroPhysV3`): Sail-closed `physMemWrite_dcZeroV3` and `dz_forInV3` -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Leak

namespace IsaWitness.Release.Export.UserZeroPhysV3Closed
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- **D1210 `ZeroPhysV3` (Row 99)**: one DCZero physical byte write preserves registers,
produces an empty V3 data trace, and emits no SVE data event, completely closed down to Sail. -/
theorem physMemWrite_dcZeroV3_closed (ad : AddressDescriptor) (acc : AccessDescriptor)
    (v : BitVec (8 * 1)) (hk : acc.acctype = .AccessType_DCZero)
    (s t : State) (ret : PhysMemRetStatus)
    (h : PhysMemWrite ad 1 acc none v s = .ok ret t) :
    t.regs = s.regs ∧ EventsPrefixZva s t ∧
      dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3.physMemWrite_dcZeroV3 ad acc v hk s t ret h

/-- Sail-closed `forIn` loop invariant for DCZero physical byte writes. -/
theorem dz_forInV3_closed {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (R : Regs)
    (hb : ∀ i b s st t, s.regs = R → body i b s = .ok st t →
      t.regs = R ∧ EventsPrefixZva s t ∧
        dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t)
    {s t : State} {res : β} (hs : s.regs = R)
    (hrun : (forIn range init body : SailM β) s = .ok res t) :
    t.regs = R ∧ EventsPrefixZva s t ∧
      dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroPhysV3.dz_forInV3 range init body R hb s res t hs hrun

end IsaWitness.Release.Export.UserZeroPhysV3Closed
end
