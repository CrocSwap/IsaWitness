/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.StructureEntryCore
public import IsaWitness.Cycle.Proof.User.Lanes.NoLaneChange24
public import IsaWitness.Cycle.Proof.User.Faults.StructureStoreExit
public import IsaWitness.Cycle.Proof.User.Faults.StoreLaneRun

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `StructureStoreCycle` — St1–St4 store structure-entry cycle bounds -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.User.Lanes

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- Any SIMD structure store entry that preserves `projRegs` satisfies `LaneAgree []` and
preserves all scalar registers and all 32 vector registers. -/
theorem structureStore_allRegs_preserved {s t : State} (h : projRegs t = projRegs s) :
    LaneAgree [] (projRegs s) (projRegs t) ∧
    (∀ i : Fin 32, (projRegs t).vlow i = (projRegs s).vlow i) :=
  ⟨LaneAgree.of_eq h, fun i => by rw [h]⟩

/-- Combine `EntryOffsetFP` or `StoreLaneRun` at EC=0x24 into exact `projRegs t = projRegs s`. -/
theorem cycle_store_exact_ec24 {s t : State}
    (h : (EntryOffsetFP s t ∨ projRegs t = projRegs s) ∧ EntryHostPC s t)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24) :
    projRegs t = projRegs s ∧ EntryHostPC s t := by
  refine ⟨?_, h.2⟩
  rcases h.1 with exactExit | storeEq
  · exact EntryOffsetFP.exact24 exactExit ec
  · exact storeEq

/-- On any `StructureEntry`, scalar registers are always preserved even before form dispatch. -/
theorem structureStore_scalar_preserved {real : Type} [SailReal real]
    {inv : InventoryWitnesses} {s t : State} (h : StructureEntry real inv s t) :
    {projRegs s with vlow := (projRegs t).vlow} = projRegs t :=
  h.scalar

end IsaWitness.Cycle.Proof.User.Faults
