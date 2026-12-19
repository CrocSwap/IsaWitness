/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Lanes.NoLaneChange24
public import IsaWitness.Cycle.Proof.User.Lanes.StructureOrderDefs

@[expose] public noncomputable section

/-! # User Lane L5A (`M3`): `LaneSplitCore` — D393 LD2/LD3 page-split geometry and refutations -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- LD2 split address arithmetic: `0xff8 + 8 = 0x1000` crosses the 4 KiB page boundary. -/
theorem ld2Split_addr_step : (0xff8#64 : BitVec 64) + 8#64 = 0x1000#64 := by decide
theorem ld2Split_page_low : ((0xff8#64 : BitVec 64).toNat >>> 12) = 0 := by decide
theorem ld2Split_page_high : ((0x1000#64 : BitVec 64).toNat >>> 12) = 1 := by decide

/-- LD3 split address arithmetic (`LaneTriple`): `0xff0 -> 0xff8 -> 0x1000` (2 mapped, 1 absent). -/
theorem ld3Split_addr_step1 : (0xff0#64 : BitVec 64) + 8#64 = 0xff8#64 := by decide
theorem ld3Split_addr_step2 : (0xff8#64 : BitVec 64) + 8#64 = 0x1000#64 := by decide
theorem ld3Split_page_0 : ((0xff0#64 : BitVec 64).toNat >>> 12) = 0 := by decide
theorem ld3Split_page_1 : ((0xff8#64 : BitVec 64).toNat >>> 12) = 0 := by decide
theorem ld3Split_page_2 : ((0x1000#64 : BitVec 64).toNat >>> 12) = 1 := by decide

/-- Any observable change to `vlow i` at an EC=0x24 abort refutes `EntryOffsetFP`. -/
theorem not_entryOffsetFP_of_vlow_ne {s t : State} {i : Fin 32}
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24)
    (hne : (projRegs t).vlow i ≠ (projRegs s).vlow i) :
    ¬ EntryOffsetFP s t := by
  intro h
  exact hne (congrFun (congrArg UserRegs.vlow (EntryOffsetFP.exact24 h ec)) i)

/-- Under `EntryOffsetFP s t ∨ StructureEntry real inv s t`, an observable `vlow` change at
EC=0x24 forces the `StructureEntry` branch. -/
theorem structureEntry_of_vlow_ne {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {s t : State} {i : Fin 32}
    (h : EntryOffsetFP s t ∨ StructureEntry real inv s t)
    (ec : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24)
    (hne : (projRegs t).vlow i ≠ (projRegs s).vlow i) :
    StructureEntry real inv s t := by
  rcases h with exactExit | split
  · exact (not_entryOffsetFP_of_vlow_ne ec hne exactExit).elim
  · exact split

end IsaWitness.Cycle.Proof.User.Lanes
