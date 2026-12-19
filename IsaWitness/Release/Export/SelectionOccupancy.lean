/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P.Draws

public section
namespace IsaWitness.Release.InstructionOccupancy
open IsaWitness.Std IsaWitness.Std.SveV1
set_option autoImplicit false

/-- Use the same state and encoded word that realize the instruction case. -/
private theorem fromDraws {k : DeltaKey} {w : BitVec 32} (d : RegisterDraws k w) :
    ∃ v floor s, select v floor = some (.extra k) ∧ Ready k s := by
  obtain ⟨_, _, _, _, _, _, _, s, ready, _, _⟩ := d.witness
  exact ⟨w, some (-1), s, d.selected, ready⟩

theorem cntbReady : ∃ w floor s,
    select w floor = some (.extra .cntb) ∧ Ready .cntb s :=
  fromDraws cntbDraws

theorem dupReady : ∃ w floor s,
    select w floor = some (.extra .dup) ∧ Ready .dup s :=
  fromDraws dupDraws

theorem ptrueReady : ∃ w floor s,
    select w floor = some (.extra .ptrue) ∧ Ready .ptrue s :=
  fromDraws ptrueDraws

theorem whileloReady : ∃ w floor s,
    select w floor = some (.extra .whilelo) ∧ Ready .whilelo s :=
  fromDraws whileloDraws

theorem selectedReady : ∃ k w floor s, select w floor = some (.extra k) ∧ Ready k s :=
  ⟨.cntb, cntbReady⟩

end IsaWitness.Release.InstructionOccupancy
