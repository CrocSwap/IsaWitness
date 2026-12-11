/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.FeatureProgram
public import IsaWitness.Std.Kit.SimdVectorStore

public section

-- CORE: A SIMD result runs after the common access gates and consumes its fixed computation draws.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.VectorResult

@[expose]
def prog {n : Nat} (sites : List Nat) (dst : Fin 32) (value : Regs → BitVec n) : Prog :=
  checkAdvSimd (BtiStep.bumps sites (SimdReg.writeV dst value))

@[expose]
def reads : List Loc :=
  BtiStep.btiReads ++ accessReads ++ SimdReg.lengthReads ++ VectorEnable.stateReads ++
    (List.finRange 32).map Loc.z

/-- The result-side equation for a SIMD form with one vector destination. -/
@[expose]
def ResultEquation {n : Nat} (model : SailM Unit) (sites : List Nat) (dst : Fin 32)
    (value : Regs → BitVec n) : Prop :=
  ∀ s : State, model s =
    match AArch64_CheckFPAdvSIMDEnabled () s with
    | .ok _ t => V_set dst.val n (value t.regs) (BtiStep.bumpsState sites t)
    | .error e t => .error e t

end IsaWitness.Std.VectorResult
