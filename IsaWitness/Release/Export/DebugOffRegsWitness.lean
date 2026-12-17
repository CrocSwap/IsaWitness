/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.LtbCt0Witness
public import IsaWitness.ModelIface.Step.Export.DebugOffRegs

/-!
# `IsaWitness.Release.Export.DebugOffRegsWitness`: D2049 witness of `debugOff_of_regs`

The hypotheses of `DebugOffRegs.debugOff_of_regs` hold together at a real non-identity pair: the CT0
witness state `stK true` (debug off) and the same state with a memory byte rewritten (same
registers, different memory), at the closed `SveV1Closed` step supplier.
-/

@[expose] public section
namespace IsaWitness.Release.Export.DebugOffRegsWitness
open Sail ArmFull IsaWitness.Std
open IsaWitness.Release.Export.LtbCt0Witness (stK off)
set_option autoImplicit false

/-- **D2049 witness of `DebugOffRegs.debugOff_of_regs`.** -/
theorem debugOff_of_regs_witness :
    IsaWitness.ModelIface.Step.StepFacts ∧ ∃ s t : State, t.regs = s.regs ∧ Debug.Off s :=
  ⟨IsaWitness.Release.Export.SveV1Closed.step_StepFacts, stK true,
    { stK true with mem := (stK true).mem.insert 0 0xAA }, rfl, off true⟩

end IsaWitness.Release.Export.DebugOffRegsWitness
