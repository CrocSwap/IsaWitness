/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.UserEntry
public import IsaWitness.Cycle.Interface.Boundary

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `NoLaneChange24` — EC=0x24 exact projection (D1048) -/

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

theorem EntryOffsetFP.exact_of_not_fp {s t : State} (h : EntryOffsetFP s t)
    (hno : ¬ fpTrapExit t) : EntryOffset s t := by
  rcases h with exact | ⟨_, fp, _⟩
  · exact exact
  · exact absurd fp hno

theorem EntryOffsetFP.exact24 {s t : State} (h : EntryOffsetFP s t)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s := by
  have hno : ¬ fpTrapExit t := by
    intro fp
    have conflict := congrArg BitVec.toNat fp
    change ((Boundary.entryEsr t).toNat >>> 26) % 64 = 44 at conflict
    rw [ec] at conflict
    contradiction
  obtain ⟨k, zero | four, eq, svc⟩ := EntryOffsetFP.exact_of_not_fp h hno
  · simpa only [zero, BitVec.sub_zero] using eq
  · have conflict := (svc four).1
    rw [ec] at conflict
    contradiction

theorem noLaneChange24 {s t : State} (h : EntryOffsetFP s t)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    (projRegs t).vlow 0 = (projRegs s).vlow 0 := by
  rw [EntryOffsetFP.exact24 h ec]

end IsaWitness.Cycle.Proof.User.Lanes
