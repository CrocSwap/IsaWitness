/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.LaneRunEC
public import IsaWitness.Std.Cycle.Proof.StructureTargets
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFP
import all IsaWitness.Std.Kit.LoadStore.Sequence
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Base.Schema.Defs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem BranchTail.structureEnd (rn : BitVec 5) (post : Option (BitVec 5)) (base off : BitVec 64) :
    BranchTail (structureExitProg rn post base off) := by
  cases post with
  | none => exact .test (.write .done) .done
  | some rm =>
    have wb (a : BitVec 64) : BranchTail (writeBaseProg rn a) := by
      unfold writeBaseProg
      split <;> exact .write .done
    have p : BranchTail (postProg rn rm base off) := by
      unfold postProg
      split
      · exact wb _
      · exact .peek fun off' => wb (base + off')
    exact .test (.write p) p

namespace LaneRunEC

theorem lane {ts : List (Fin 32)} (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) {k : Prog} (h : LaneRunEC ts k) :
    LaneRunEC (rt :: ts) (loadStructureLane sz e rt addr acc k) :=
  peek fun _ => read rt _ _ _ fun _ => writeThen rt _ h

theorem lanes (w : StructureLaneSize) (idx : Nat) (base : BitVec 64) (acc : AccessDescriptor)
    (start n : Nat) (st : BitVec 64 × Fin 32) {k : BitVec 64 × Fin 32 → Prog}
    (h : ∀ v, LaneRunEC [] (k v)) : LaneRunEC (laneTargets n st.2)
      (RangeTransfer.programFrom start n (laneStepProg w true idx base acc) st k) := by
  induction n generalizing start st with
  | zero => exact h _
  | succ n ih =>
    rw [laneTargets, RangeTransfer.programFrom]
    exact lane _ _ _ _ _ (ih (start+1) (_, nextVectorReg st.2))

theorem replicate (sz : StructureSize) (base : BitVec 64) (acc : AccessDescriptor)
    (start n : Nat) (st : BitVec 64 × Fin 32) {k : BitVec 64 × Fin 32 → Prog}
    (h : ∀ v, LaneRunEC [] (k v)) : LaneRunEC (laneTargets n st.2)
      (RangeTransfer.programFrom start n (replicateStepProg sz base acc) st k) := by
  induction n generalizing start st with
  | zero => exact h _
  | succ n ih =>
    rw [laneTargets, RangeTransfer.programFrom]
    exact read _ _ _ _ fun _ => writeThen _ _ (ih (start+1) (_, nextVectorReg st.2))

theorem singleTransfers (n : Nat) (f : SingleStructureFormat true) (rt : Fin 32)
    (base : BitVec 64) (a : AccessDescriptor) (rn : BitVec 5) (post : Option (BitVec 5)) :
    LaneRunEC (laneTargets n rt) (transferLoopProg n true f rt base a (structureExitProg rn post base)) := by
  cases f with
  | lane w i =>
    exact lanes w i.val base a 0 n (0#64, rt) (k := fun st => structureExitProg rn post base st.1)
      fun _ => finish (.structureEnd _ _ _ _)
  | replicate sz =>
    exact replicate sz base a 0 n (0#64, rt) (k := fun st => structureExitProg rn post base st.1)
      fun _ => finish (.structureEnd _ _ _ _)

end LaneRunEC
end
end IsaWitness.Std.Cycle.Proof
