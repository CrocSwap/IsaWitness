/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.EntryCycle357S
import all IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem EntryOffsetFP.exact24 {s t : State} (h : EntryOffsetFP s t)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) : projRegs t = projRegs s := by
  have no : ¬ fpTrapExit t := by
    intro fp
    have conflict := congrArg BitVec.toNat fp
    change ((Boundary.entryEsr t).toNat >>> 26) % 64 = 44 at conflict
    rw [ec] at conflict
    contradiction
  obtain ⟨k, zero | four, eq, svc⟩ := h.exact_of_not_fp no
  · simpa only [zero, BitVec.sub_zero] using eq
  · have conflict := (svc four).1
    rw [ec] at conflict
    contradiction

theorem noLaneChange24 {s t : State} (h : EntryOffsetFP s t)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    (projRegs t).vlow 0 = (projRegs s).vlow 0 := by
  rw [h.exact24 ec]

end
end IsaWitness.Std.Cycle.Proof
