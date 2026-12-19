/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCycle
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `StructureClearTop` — clearTop collapse of residual system dispatch -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- Any word matching a form whose value has bit 31 set also has bit 31 set. -/
theorem word_bit31_of_mask {w : BitVec 32} {f : Form}
    (hmask : w &&& f.mask = f.value) (hval : f.value.getLsbD 31 = true) :
    w.getLsbD 31 = true := by
  rw [← hmask, BitVec.getLsbD_and] at hval
  exact (Bool.and_eq_true_iff.mp hval).1

/-- Clear-top collapse: if the fetched word has bit 31 clear, any residual branch requiring
bit 31 set is impossible, leaving `EntryOffsetFP ∨ StructureEntry`. -/
theorem entryStructure_clearTop_of_dispatch {real : Type} [SailReal real]
    {inv : InventoryWitnesses} {s t : State} {P : BitVec 32 → Prop} {w : BitVec 32}
    (hdisp : ((EntryOffsetFP s t ∨ StructureEntry real inv s t) ∨
      (∃ w', cycleA64Word s = some w' ∧ w'.getLsbD 31 = true ∧ P w')) ∧
      EntryHostPC s t)
    (obs : cycleA64Word s = some w) (clear : w.getLsbD 31 = false) :
    (EntryOffsetFP s t ∨ StructureEntry real inv s t) ∧ EntryHostPC s t := by
  refine ⟨?_, hdisp.2⟩
  rcases hdisp.1 with hmain | ⟨w', obs', hbit, _⟩
  · exact hmain
  · cases Option.some.inj (obs.symm.trans obs')
    rw [clear] at hbit
    cases hbit

end IsaWitness.Cycle.Proof.User.Lanes
