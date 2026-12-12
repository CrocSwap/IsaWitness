/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureEntryLd2
import all IsaWitness.Std.Cycle.Proof.StructureOrderDefs
import all IsaWitness.Std.Cycle.Proof.StructureTargets
import all IsaWitness.Std.Cycle.Proof.LaneRunDefs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld3Lane

/-! # D393 StructureEntryThree: an LD3 (single structure) fault changes at most the first two targets

`StructureEntry.prefixTargets` generalizes `StructureEntry.twoTargets`: when the decoded schedule is `n + 1`
consecutive registers, the faulting prefix lies in the first `n`. For LD3 (single structure, lane) only the first two
destinations can differ (`StructureEntry.ld3Lane`). -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
  {real : Type} [SailReal real]

theorem laneTargets_length : ∀ (n : Nat) (rt : Fin 32), (laneTargets n rt).length = n
  | 0, _ => rfl
  | n + 1, rt => by simp [laneTargets, laneTargets_length n]

theorem laneTargets_take : ∀ (n k : Nat) (rt : Fin 32), k ≤ n →
    (laneTargets (n + 1) rt).take k = (laneTargets n rt).take k
  | _, 0, _, _ => by simp
  | 0, _ + 1, _, h => by omega
  | n + 1, k + 1, rt, h => by
    have ih := laneTargets_take n k (nextVectorReg rt) (by omega)
    simp only [laneTargets, List.take_succ_cons] at ih ⊢
    rw [ih]

/-- A fault in a schedule of `n + 1` consecutive registers changes only the first `n`. -/
theorem StructureEntry.prefixTargets (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t)
    {w : BitVec 32} (obs : cycleA64Word s = some w) {rt : Fin 32} {n : Nat}
    (sched : structureTargets w = laneTargets (n + 1) rt) :
    LaneAgree (laneTargets n rt) (projRegs s) (projRegs t) := by
  obtain ⟨word, actual, ⟨pre, i, rest, eq, agree⟩, _⟩ := h.wordBound H
  cases Option.some.inj (actual.symm.trans obs)
  rw [sched] at eq
  have len : pre.length ≤ n := by
    have := congrArg List.length eq
    simp only [laneTargets_length, List.length_append, List.length_cons] at this
    omega
  have hpre : pre = (laneTargets n rt).take pre.length := by
    rw [← laneTargets_take n pre.length rt len, eq]
    simp
  refine ⟨agree.1, fun j hj => agree.2 j fun hm => hj ?_⟩
  rw [hpre] at hm
  exact List.mem_of_mem_take hm

/-- **StructureEntryThree.** -/
theorem StructureEntry.ld3Lane (H : S3Hyp inv s c acc) (h : StructureEntry real inv s t)
    (v : Ld3Lane.Fields) (obs : cycleA64Word s = some (Ld3Lane.encode v)) :
    LaneAgree [target v.rt, nextVectorReg (target v.rt)] (projRegs s) (projRegs t) := by
  apply h.prefixTargets H obs (n := 2)
  unfold structureTargets
  rw [Ld3Lane.field_rt]
  simp only [Ld3Lane.encode, BitVec.getLsbD_append]
  simp (config := {decide := true})

end
end IsaWitness.Std.Cycle.Proof
