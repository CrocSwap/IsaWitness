/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Supply.Model.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace IsaWitness.Std.Forms.ScalarFP
open IsaWitness.ModelIface.Step.Supply.ModelDefs
def cumulativeBit : FPExc → Nat
  | .FPExc_InvalidOp => 0
  | .FPExc_DivideByZero => 1
  | .FPExc_Overflow => 2
  | .FPExc_Underflow => 3
  | .FPExc_Inexact => 4
  | .FPExc_InputDenorm => 7

def trapSyndrome (record : ExceptionRecord) (unknown : BitVec 3)
    (accumulated : BitVec 8) : ExceptionRecord :=
  let syndrome := BitVec.update record.syndrome 23 (Bit 1#1)
  let syndrome := Sail.BitVec.updateSubrange syndrome 10 8 unknown
  let split := (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access accumulated 7])) +++
    Sail.BitVec.extractLsb accumulated 4 0
  let syndrome := Sail.BitVec.updateSubrange syndrome 7 7 (Sail.BitVec.extractLsb split 5 5)
  let syndrome := Sail.BitVec.updateSubrange syndrome 4 0 (Sail.BitVec.extractLsb split 4 0)
  { record with syndrome }

def trapEnabled (except : FPExc) (fpcr : BitVec 64) : Bool :=
  (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access fpcr
    (Sail.Int.toNatChecked ((cumulativeBit except : Int) + 8))])) == 1#1

def exceptionPlan (except : FPExc) (fpcr : BitVec 64) (r : Regs) : Bool × List Nat :=
  if trapEnabled except fpcr then
    if streaming r then fullA64Plan r else (true, [])
  else (false, [])

end IsaWitness.Std.Forms.ScalarFP
