/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6SimdStruct
public import IsaWitness.Cycle.Proof.L6.L5A.StructureEntryCore

@[expose] public noncomputable section

/-! # L6 Lane L5A (`M3`): `StructureEntrySimdStruct` — `L6SimdStructFacts` bridge (D1048) -/

open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.L6.L5A
set_option autoImplicit false

theorem laneTripleOutcome_of_ec24 {s t : State} (nz : t.regs.PSTATE.EL ≠ 0#2)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 36) :
    LaneTripleOutcome s t :=
  ⟨nz, ec⟩

theorem laneTripleOutcome_of_structureEntry {real : Type} [SailReal real]
    {inv : InventoryWitnesses} {s t : State} (h : StructureEntry real inv s t)
    (nz : t.regs.PSTATE.EL ≠ 0#2) : LaneTripleOutcome s t :=
  ⟨nz, h.2.1⟩

/-- Phase 0 `[F]` `L6SimdStructFacts` instance. -/
theorem l6SimdStructFacts_inst (canon : InventoryWitnesses) : L6SimdStructFacts canon where
  laneTriple_cycle := fun _ _ _ _ _ _ _ _ _ _ _ _ nz ec => ⟨nz, ec⟩

end IsaWitness.Cycle.Proof.L6.L5A
