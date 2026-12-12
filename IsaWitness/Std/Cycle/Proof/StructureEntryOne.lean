/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureEntryThree
import all IsaWitness.Std.Cycle.Proof.StructureOrderDefs
import all IsaWitness.Std.Cycle.Proof.StructureTargets
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld1LanePost

/-! # D393 StructureEntryOne: an LD1 (single structure, lane, post-index) load abort leaves the projection exact

The schedule of LD1 lane is one register, so the faulting prefix is empty (`StructureEntry.prefixTargets`, `n = 0`)
and no lane, scalar register or flag changes (`StructureEntry.ld1LanePost`). -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {real : Type} [SailReal real]

/-- Agreement outside no lanes is equality. -/
theorem laneAgree_nil {a b : UserRegs} (h : LaneAgree [] a b) : b = a := by
  have hv : a.vlow = b.vlow := funext fun j => h.2 j (by simp)
  calc b = {a with vlow := b.vlow} := h.1.symm
    _ = a := by rw [← hv]

/-- **StructureEntryOne.** -/
theorem StructureEntry.ld1LanePost (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t)
    (v : Ld1LanePost.Fields) (obs : cycleA64Word s = some (Ld1LanePost.encode v)) :
    projRegs t = projRegs s := by
  apply laneAgree_nil
  apply h.prefixTargets H obs (n := 0) (rt := target v.rt)
  unfold structureTargets
  rw [Ld1LanePost.field_rt]
  simp only [Ld1LanePost.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

end
end IsaWitness.Std.Cycle.Proof
