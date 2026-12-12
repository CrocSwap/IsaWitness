/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureEntryWord
import all IsaWitness.Std.Cycle.Proof.StructureOrderDefs
import all IsaWitness.Std.Cycle.Proof.StructureTargets
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2Lane
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {real : Type} [SailReal real]

/-- Even if Rt = 31 and the next destination wraps to V0, only Rt can differ. -/
theorem StructureEntry.twoTargets (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t)
    {w : BitVec 32} (obs : cycleA64Word s = some w) {rt : Fin 32}
    (two : structureTargets w = laneTargets 2 rt) :
    LaneAgree [rt] (projRegs s) (projRegs t) := by
  obtain ⟨word, actual, ⟨pre,i,rest,eq,agree⟩, _⟩ := h.wordBound H
  cases Option.some.inj (actual.symm.trans obs)
  rw [two] at eq
  refine ⟨agree.1, fun j hj => agree.2 j ?_⟩
  cases pre with
  | nil => simp
  | cons a more =>
    have len := congrArg List.length eq
    simp only [laneTargets, List.length_cons, List.length_nil, List.length_append] at len
    have empty : more = [] := List.length_eq_zero_iff.mp (by omega)
    subst more
    have first : rt = a := (List.cons.inj eq).1
    exact first ▸ hj

theorem StructureEntry.ld2Lane (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t)
    (v : Ld2Lane.Fields) (obs : cycleA64Word s = some (Ld2Lane.encode v)) :
    LaneAgree [target v.rt] (projRegs s) (projRegs t) := by
  apply h.twoTargets H obs
  unfold structureTargets
  rw [Ld2Lane.field_rt]
  simp only [Ld2Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

end
end IsaWitness.Std.Cycle.Proof
