/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.VectorArithmetic.PairSpec.Defs
import all IsaWitness.Std.Forms.VectorArithmetic.PairSpec.Defs
public import IsaWitness.Std.Forms.VectorPermute.Layout

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.VectorLogical IsaWitness.Std.Forms.VectorPermute
set_option autoImplicit false

namespace IsaWitness.Std.Forms.VectorArithmetic.PairSpec

theorem exec_eq {F : Type} {wide : F → Bool} (selected : (x : F) → Option (Layout (wide x)))
    (dst : F → Fin 32) (width : (x : F) → Layout (wide x) → Nat)
    (sites : (x : F) → Layout (wide x) → List Nat)
    (value : (x : F) → (l : Layout (wide x)) → Regs → BitVec (width x l))
    (reads : ∀ x l, ReadsRegs VectorResult.reads (value x l))
    (execute : (x : F) → Layout (wide x) → SailM Unit)
    (legal : ∀ x l, SimdReg.Width (width x l))
    (model : ∀ x l, VectorResult.ResultEquation (execute x l) (sites x l) (dst x) (value x l)) :
    ReadyBtiStep.ExecEq (fun x => body (selected x) (execute x)) (exec selected dst width sites value reads) := by
  intro x s ready
  cases h : selected x with
  | none => simp only [body, exec, h, Prog.run_raise]; rfl
  | some l =>
    simp only [body, exec, h]
    exact VectorResult.result_run (legal x l) (model x l) s ready

end IsaWitness.Std.Forms.VectorArithmetic.PairSpec
