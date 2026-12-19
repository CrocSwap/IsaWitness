/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.DecodeNoErr
public import IsaWitness.ModelIface.Step.Export.UserMappedPage

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open ArmFull IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped
set_option autoImplicit false

export _root_.IsaWitness.Release.TwoRun
  (btiFault_of_btype)

theorem seeWrite : ∃ (see : Int) (s : State), s.regs.PSTATE.BTYPE = 0#2 ∧
    ∃ t : State, t.regs = Register.SEE.set see s.regs :=
  ⟨0, start, rfl, { start with regs := Register.SEE.set 0 start.regs }, rfl⟩

export _root_.IsaWitness.Release.TwoRun (occLabel_ok)

end IsaWitness.Release.Export.InstructionFacts.TwoRun
