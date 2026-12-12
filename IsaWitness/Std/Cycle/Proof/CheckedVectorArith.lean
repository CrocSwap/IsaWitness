/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
public import IsaWitness.Std.Cycle.Proof.FaultOrderFields
import all IsaWitness.Std.Kit.FieldReadyBtiStep

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] def indexOfVectorArith {f : Form} (_ : FormWitness f) : Form := f

private theorem okVectorArith0 : StaticFaultForm Forms.VectorArithmetic.AbsScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith1 : StaticFaultForm Forms.VectorArithmetic.AbsVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith2 : StaticFaultForm Forms.VectorArithmetic.NegScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith3 : StaticFaultForm Forms.VectorArithmetic.NegVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith4 : StaticFaultForm Forms.VectorArithmetic.AddScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith5 : StaticFaultForm Forms.VectorArithmetic.AddVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith6 : StaticFaultForm Forms.VectorArithmetic.SubScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith7 : StaticFaultForm Forms.VectorArithmetic.SubVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith8 : StaticFaultForm Forms.VectorArithmetic.Cls.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith9 : StaticFaultForm Forms.VectorArithmetic.Clz.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith10 : StaticFaultForm Forms.VectorArithmetic.CmgeZeroScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith11 : StaticFaultForm Forms.VectorArithmetic.Cnt.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith12 : StaticFaultForm Forms.VectorArithmetic.Rbit.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith13 : StaticFaultForm Forms.VectorArithmetic.Rev16.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith14 : StaticFaultForm Forms.VectorArithmetic.Rev32.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorArith15 : StaticFaultForm Forms.VectorArithmetic.Rev64.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

@[expose] noncomputable def formsVectorArith : List Form :=
  [indexOfVectorArith Forms.VectorArithmetic.AbsScalar.witness,
   indexOfVectorArith Forms.VectorArithmetic.AbsVector.witness,
   indexOfVectorArith Forms.VectorArithmetic.NegScalar.witness,
   indexOfVectorArith Forms.VectorArithmetic.NegVector.witness,
   indexOfVectorArith Forms.VectorArithmetic.AddScalar.witness,
   indexOfVectorArith Forms.VectorArithmetic.AddVector.witness,
   indexOfVectorArith Forms.VectorArithmetic.SubScalar.witness,
   indexOfVectorArith Forms.VectorArithmetic.SubVector.witness,
   indexOfVectorArith Forms.VectorArithmetic.Cls.witness,
   indexOfVectorArith Forms.VectorArithmetic.Clz.witness,
   indexOfVectorArith Forms.VectorArithmetic.CmgeZeroScalar.witness,
   indexOfVectorArith Forms.VectorArithmetic.Cnt.witness,
   indexOfVectorArith Forms.VectorArithmetic.Rbit.witness,
   indexOfVectorArith Forms.VectorArithmetic.Rev16.witness,
   indexOfVectorArith Forms.VectorArithmetic.Rev32.witness,
   indexOfVectorArith Forms.VectorArithmetic.Rev64.witness]

theorem checkedVectorArith : CheckedFaults formsVectorArith := by
  refine CheckedFaults.cons Forms.VectorArithmetic.AbsScalar.witness rfl okVectorArith0 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.AbsVector.witness rfl okVectorArith1 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.NegScalar.witness rfl okVectorArith2 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.NegVector.witness rfl okVectorArith3 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.AddScalar.witness rfl okVectorArith4 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.AddVector.witness rfl okVectorArith5 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SubScalar.witness rfl okVectorArith6 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SubVector.witness rfl okVectorArith7 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Cls.witness rfl okVectorArith8 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Clz.witness rfl okVectorArith9 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmgeZeroScalar.witness rfl okVectorArith10 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Cnt.witness rfl okVectorArith11 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Rbit.witness rfl okVectorArith12 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Rev16.witness rfl okVectorArith13 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Rev32.witness rfl okVectorArith14 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Rev64.witness rfl okVectorArith15 ?_
  exact CheckedFaults.nil

end
end IsaWitness.Std.Cycle.Proof

