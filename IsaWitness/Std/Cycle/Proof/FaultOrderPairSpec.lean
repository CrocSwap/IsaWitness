/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultOrderFields
public import IsaWitness.Std.Forms.VectorArithmetic.PairSpec
import all IsaWitness.Std.Forms.VectorArithmetic.PairSpec.Defs
open Sail ArmFull IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorArithmetic IsaWitness.Std.Forms.VectorPermute
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

-- CORE: failure precedes vector writeback on a rejected layout.
theorem FaultOrder.pairSpec {F : Type} {wide : F → Bool} (selected : (x : F) → Option (Layout (wide x)))
    (dst : F → Fin 32) (width : (x : F) → Layout (wide x) → Nat)
    (sites : (x : F) → Layout (wide x) → List Nat)
    (value : (x : F) → (l : Layout (wide x)) → Regs → BitVec (width x l))
    (reads : ∀ x l, ReadsRegs VectorResult.reads (value x l)) (x : F) :
    FaultOrder ((PairSpec.exec selected dst width sites value reads).prog x) := by
  simp only [PairSpec.exec]
  split
  · exact FaultOrder.fail
  · apply FaultOrder.vector

end
end IsaWitness.Std.Cycle.Proof

