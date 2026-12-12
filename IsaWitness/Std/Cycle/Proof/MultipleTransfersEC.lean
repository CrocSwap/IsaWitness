/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.LaneTransfersEC
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLoop.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFP
open Sail ArmFull IsaWitness.Std IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace LaneRunEC

theorem registers (sz : StructureSize) (base : BitVec 64) (a : AccessDescriptor)
    (e start n : Nat) (st : StructureCursor) {k : StructureCursor → Prog}
    {ts : List (Fin 32)} (h : ∀ v, LaneRunEC ts (k v)) :
    LaneRunEC (laneTargets n st.2 ++ ts)
      (RangeTransfer.programFrom start n (fun _ => elementProg sz true base a e) st k) := by
  induction n generalizing start st with
  | zero => exact h _
  | succ n ih =>
    rw [laneTargets, List.cons_append, RangeTransfer.programFrom]
    exact lane _ _ _ _ _ (ih (start + 1) (_, rotateRegister st.2 1))

theorem elements (sz : StructureSize) (base : BitVec 64) (a : AccessDescriptor)
    (count : Nat) (rt : Fin 32) (start n : Nat) (off : BitVec 64) {k : BitVec 64 → Prog}
    {ts : List (Fin 32)} (h : ∀ v, LaneRunEC ts (k v)) :
    LaneRunEC ((List.replicate n (laneTargets count rt)).flatten ++ ts)
      (RangeTransfer.programFrom start n
        (fun e p rest => structureRegisters sz true base a count e (p, rt) (fun c => rest c.1)) off k) := by
  induction n generalizing start off with
  | zero => exact h _
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, RangeTransfer.programFrom]
    unfold structureRegisters RangeTransfer.program
    exact registers sz base a start 0 count (off, rt) fun _ => ih (start + 1) _

theorem repeats (sz : StructureSize) (shape : StructureShape) (base : BitVec 64)
    (a : AccessDescriptor) (rt : Fin 32) (start n : Nat) (off : BitVec 64) {k : BitVec 64 → Prog}
    (h : ∀ v, LaneRunEC [] (k v)) : LaneRunEC (multipleTargets sz shape rt start n)
      (RangeTransfer.programFrom start n
        (fun r p rest => structureElements sz true base a shape.registers (rotateRegister rt r) p rest)
        off k) := by
  induction n generalizing start off with
  | zero => exact h _
  | succ n ih =>
    rw [multipleTargets, RangeTransfer.programFrom]
    unfold structureElements RangeTransfer.program
    exact elements _ _ _ _ _ 0 _ _ fun _ => ih (start+1) _

theorem multipleTransfers (sz : StructureSize) (shape : StructureShape) (base : BitVec 64)
    (a : AccessDescriptor) (rt : Fin 32) (rn : BitVec 5) (post : Option (BitVec 5)) :
    LaneRunEC (multipleTargets sz shape rt 0 shape.repeats)
      (structureTransfers sz shape true base a rt 0#64 (structureExitProg rn post base)) :=
  repeats sz shape base a rt 0 shape.repeats 0#64 fun _ => finish (.structureEnd _ _ _ _)

end LaneRunEC
end
end IsaWitness.Std.Cycle.Proof
