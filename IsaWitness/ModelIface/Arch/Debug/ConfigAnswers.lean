/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
namespace IsaWitness.Std.Debug
set_option autoImplicit false

private theorem upd_full32_local (r y : BitVec 32) :
    Sail.BitVec.updateSubrange r 31 0 y = y := by
  ext i hi
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getElem_or,
    BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft, hi]

theorem edscr_answers (s : State) :
    Answers (EDSCR_read ()) s (IsaWitness.Std.Exception.edscrB s.regs) := by
  intro t same
  rw [← same.1]
  exact ⟨t, rfl, rfl, rfl, rfl, rfl⟩

theorem edeccr_answers (s : State) :
    Answers (EDECCR_read ()) s (BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32) := by
  intro t same
  rw [← same.1]
  refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
  change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
    (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
  rw [upd_full32_local]

end IsaWitness.Std.Debug
