/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.FaultCase387
public import IsaWitness.Std.Cycle.Proof.AccessDecode
public import IsaWitness.Std.Forms.VectorLogical.FmovImmediate
public import IsaWitness.Std.Cycle.Proof.FpOnlyNegated
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.RealBtiStep.Defs
import all IsaWitness.Std.Model.BtiStep
open Sail ArmFull IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

open Forms.VectorLogical

-- CORE: both variants reject before committing the immediate to the vector register.
theorem AccessExit.imm {W : Footprint} {x : State} (wide : Bool) (d : Fin 32)
    (v : BitVec (dataSize wide)) : AccessExit W x (writeImm wide d v) :=
  AccessExit.checkAdvSimd (AccessExit.of_fpStop (FpStop.writeV d (fun _ => v)))

private theorem accessFmovHalfImmediate : AccessForm FmovHalfImmediate.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := FmovHalfImmediate.body) hd hs _ cs hc
  intro b
  unfold FmovHalfImmediate.body halfProgram SimdAccess.testRegs
  exact AccessExit.closed.test (AccessExit.eodW b (AccessExit.imm _ _ _))
    (AccessExit.eodW b AccessExit.undefined)

private theorem accessFmovImmediate : AccessForm FmovImmediate.witness := by
  intro W x hs hd cs hc R _ _ a
  apply AccessExit.realCases (D := FmovImmediate.body) hd hs _ cs hc
  intro b
  unfold FmovImmediate.body fullProgram
  apply AccessExit.closed.bump
  split
  · exact AccessExit.eodW b AccessExit.undefined
  · exact AccessExit.closed.bumps _ (AccessExit.eodW b (AccessExit.imm _ _ _))

@[expose] noncomputable def formsFpImm : List Form :=
  [FmovHalfImmediate.form, FmovImmediate.form]

theorem checkedFpImm : CheckedAccess formsFpImm := by
  refine CheckedAccess.cons (w := FmovHalfImmediate.witness) rfl accessFmovHalfImmediate ?_
  refine CheckedAccess.cons (w := FmovImmediate.witness) rfl accessFmovImmediate ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof

