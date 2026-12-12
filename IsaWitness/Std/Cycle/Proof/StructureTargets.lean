/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureLoop.Defs
open IsaWitness.Std.LdstKit
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
@[expose] public section

/-- Consecutive vector destinations with architectural wrap at register 32. -/
def laneTargets : Nat → Fin 32 → List (Fin 32)
  | 0, _ => []
  | n+1, rt => rt :: laneTargets n (nextVectorReg rt)

/-- One group of consecutive registers per element, then restart at the
next register for each repeat of the structure shape. -/
def multipleTargets (sz : StructureSize) (shape : StructureShape) (rt : Fin 32)
    (start : Nat) : Nat → List (Fin 32)
  | 0 => []
  | n+1 => (List.replicate sz.elements (laneTargets shape.registers (rotateRegister rt start))).flatten ++
      multipleTargets sz shape rt (start + 1) n

end
end IsaWitness.Std.Cycle.Proof
