/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLoop.Defs

@[expose] public section
open IsaWitness.Std.LdstKit
namespace IsaWitness.Cycle.Proof.User.Lanes
set_option autoImplicit false

/-- Target register index from a 5-bit encoding field. -/
def targetReg (rt : BitVec 5) : Fin 32 := ⟨rt.toNat, rt.isLt⟩

/-- Architectural next vector register modulo 32. -/
def nextVectorReg (rt : Fin 32) : Fin 32 :=
  ⟨(rt.val + 1) % 32, Nat.mod_lt _ (by decide)⟩

/-- Rotate a vector register index forward by `delta` modulo 32. -/
def rotateRegister (first : Fin 32) (delta : Nat) : Fin 32 :=
  ⟨(first.val + delta) % 32, Nat.mod_lt _ (by decide)⟩

/-- Consecutive vector destinations with architectural wrap at register 32. -/
def laneTargets : Nat → Fin 32 → List (Fin 32)
  | 0, _ => []
  | n + 1, rt => rt :: laneTargets n (nextVectorReg rt)

/-- One group of consecutive registers per element, then restart at the
next register for each repeat of the structure shape. -/
def multipleTargets (sz : StructureSize) (shape : StructureShape) (rt : Fin 32)
    (start : Nat) : Nat → List (Fin 32)
  | 0 => []
  | n + 1 =>
    (List.replicate sz.elements (laneTargets shape.registers (rotateRegister rt start))).flatten ++
      multipleTargets sz shape rt (start + 1) n

end IsaWitness.Cycle.Proof.User.Lanes
