/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureEntryThree
import all IsaWitness.Std.Cycle.Proof.StructureOrderDefs
import all IsaWitness.Std.Cycle.Proof.StructureTargets
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld4Lane

/-! # D393 StructureEntryFour: an LD4 (single structure) fault changes at most the first three targets -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {real : Type} [SailReal real]

/-- **StructureEntryFour.** -/
theorem StructureEntry.ld4Lane (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t)
    (v : Ld4Lane.Fields) (obs : cycleA64Word s = some (Ld4Lane.encode v)) :
    LaneAgree [target v.rt, nextVectorReg (target v.rt), nextVectorReg (nextVectorReg (target v.rt))]
      (projRegs s) (projRegs t) := by
  apply h.prefixTargets H obs (n := 3)
  unfold structureTargets
  rw [Ld4Lane.field_rt]
  simp only [Ld4Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

end
end IsaWitness.Std.Cycle.Proof
