/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SeeReset

/-! The termination opcode is a model input. Resetting SEE cannot clear an armed opcode. -/
public section
namespace IsaWitness.Cycle.Export.ModelEmulator
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- At initialization the model accepts exactly the unset opcode, even after SEE reset. -/
theorem initialized_iff (s : State) (op : Option (BitVec 32)) :
    ModelEmulatorOff (seeReset
      { s with regs := Register.__emulator_termination_opcode.set op s.regs }) ↔ op = none :=
  Iff.rfl

/-- Use the caller's actual state, with no substitution of a fresh initial state. -/
theorem atEntry (s : State) :
    ModelEmulatorOff (seeReset s) ↔ Register.__emulator_termination_opcode.get s.regs = none :=
  Iff.rfl

/-- Transfer the condition to the next entry when the footprint proof covers the opcode. -/
theorem of_agree {s t : State} {ls : List Loc}
    (agree : Agree ls s.regs t.regs) (mem : Loc.field .«__emulator_termination_opcode» ∈ ls)
    (off : ModelEmulatorOff (seeReset s)) : ModelEmulatorOff (seeReset t) := by
  have eq := congrArg Register.__emulator_termination_opcode.get (agree _ mem)
  exact (atEntry t).2 (eq.symm.trans ((atEntry s).1 off))

end IsaWitness.Cycle.Export.ModelEmulator
