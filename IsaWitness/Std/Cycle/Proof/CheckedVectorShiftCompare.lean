/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
public import IsaWitness.Std.Cycle.Proof.FaultOrderPairSpec
import all IsaWitness.Std.Kit.FieldReadyBtiStep

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] def indexOfVectorShiftCompare {f : Form} (_ : FormWitness f) : Form := f

private theorem okVectorShiftCompare0 : StaticFaultForm Forms.VectorArithmetic.CmeqZeroScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare1 : StaticFaultForm Forms.VectorArithmetic.CmgtZeroScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare2 : StaticFaultForm Forms.VectorArithmetic.CmgtZero.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare3 : StaticFaultForm Forms.VectorArithmetic.CmleZeroScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare4 : StaticFaultForm Forms.VectorArithmetic.CmleZero.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare5 : StaticFaultForm Forms.VectorArithmetic.CmeqRegScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare6 : StaticFaultForm Forms.VectorArithmetic.CmtstScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare7 : StaticFaultForm Forms.VectorArithmetic.Cmtst.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare8 : StaticFaultForm Forms.VectorArithmetic.CmgeRegScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare9 : StaticFaultForm Forms.VectorArithmetic.CmgeReg.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare10 : StaticFaultForm Forms.VectorArithmetic.CmgtRegScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare11 : StaticFaultForm Forms.VectorArithmetic.CmgtReg.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare12 : StaticFaultForm Forms.VectorArithmetic.CmhiScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare13 : StaticFaultForm Forms.VectorArithmetic.CmhsScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare14 : StaticFaultForm Forms.VectorArithmetic.CmltZeroScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare15 : StaticFaultForm Forms.VectorArithmetic.ShlScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare16 : StaticFaultForm Forms.VectorArithmetic.SliScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare17 : StaticFaultForm Forms.VectorArithmetic.SliVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare18 : StaticFaultForm Forms.VectorArithmetic.SriScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare19 : StaticFaultForm Forms.VectorArithmetic.SriVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare20 : StaticFaultForm Forms.VectorArithmetic.SrshrScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare21 : StaticFaultForm Forms.VectorArithmetic.SrshrVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare22 : StaticFaultForm Forms.VectorArithmetic.SrsraScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare23 : StaticFaultForm Forms.VectorArithmetic.SrsraVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare24 : StaticFaultForm Forms.VectorArithmetic.SshrScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare25 : StaticFaultForm Forms.VectorArithmetic.SshrVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare26 : StaticFaultForm Forms.VectorArithmetic.SsraScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare27 : StaticFaultForm Forms.VectorArithmetic.SsraVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare28 : StaticFaultForm Forms.VectorArithmetic.UrshrScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare29 : StaticFaultForm Forms.VectorArithmetic.UrshrVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare30 : StaticFaultForm Forms.VectorArithmetic.UrsraScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare31 : StaticFaultForm Forms.VectorArithmetic.UrsraVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare32 : StaticFaultForm Forms.VectorArithmetic.UshrScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare33 : StaticFaultForm Forms.VectorArithmetic.UshrVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare34 : StaticFaultForm Forms.VectorArithmetic.UsraScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorShiftCompare35 : StaticFaultForm Forms.VectorArithmetic.UsraVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

@[expose] noncomputable def formsVectorShiftCompare : List Form :=
  [indexOfVectorShiftCompare Forms.VectorArithmetic.CmeqZeroScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmgtZeroScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmgtZero.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmleZeroScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmleZero.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmeqRegScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmtstScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.Cmtst.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmgeRegScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmgeReg.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmgtRegScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmgtReg.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmhiScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmhsScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.CmltZeroScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.ShlScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SliScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SliVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SriScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SriVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SrshrScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SrshrVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SrsraScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SrsraVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SshrScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SshrVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SsraScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.SsraVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.UrshrScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.UrshrVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.UrsraScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.UrsraVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.UshrScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.UshrVector.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.UsraScalar.witness,
   indexOfVectorShiftCompare Forms.VectorArithmetic.UsraVector.witness]

theorem checkedVectorShiftCompare : CheckedFaults formsVectorShiftCompare := by
  refine CheckedFaults.cons Forms.VectorArithmetic.CmeqZeroScalar.witness rfl okVectorShiftCompare0 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmgtZeroScalar.witness rfl okVectorShiftCompare1 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmgtZero.witness rfl okVectorShiftCompare2 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmleZeroScalar.witness rfl okVectorShiftCompare3 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmleZero.witness rfl okVectorShiftCompare4 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmeqRegScalar.witness rfl okVectorShiftCompare5 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmtstScalar.witness rfl okVectorShiftCompare6 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Cmtst.witness rfl okVectorShiftCompare7 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmgeRegScalar.witness rfl okVectorShiftCompare8 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmgeReg.witness rfl okVectorShiftCompare9 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmgtRegScalar.witness rfl okVectorShiftCompare10 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmgtReg.witness rfl okVectorShiftCompare11 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmhiScalar.witness rfl okVectorShiftCompare12 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmhsScalar.witness rfl okVectorShiftCompare13 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmltZeroScalar.witness rfl okVectorShiftCompare14 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.ShlScalar.witness rfl okVectorShiftCompare15 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SliScalar.witness rfl okVectorShiftCompare16 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SliVector.witness rfl okVectorShiftCompare17 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SriScalar.witness rfl okVectorShiftCompare18 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SriVector.witness rfl okVectorShiftCompare19 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SrshrScalar.witness rfl okVectorShiftCompare20 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SrshrVector.witness rfl okVectorShiftCompare21 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SrsraScalar.witness rfl okVectorShiftCompare22 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SrsraVector.witness rfl okVectorShiftCompare23 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SshrScalar.witness rfl okVectorShiftCompare24 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SshrVector.witness rfl okVectorShiftCompare25 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SsraScalar.witness rfl okVectorShiftCompare26 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SsraVector.witness rfl okVectorShiftCompare27 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UrshrScalar.witness rfl okVectorShiftCompare28 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UrshrVector.witness rfl okVectorShiftCompare29 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UrsraScalar.witness rfl okVectorShiftCompare30 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UrsraVector.witness rfl okVectorShiftCompare31 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UshrScalar.witness rfl okVectorShiftCompare32 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UshrVector.witness rfl okVectorShiftCompare33 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UsraScalar.witness rfl okVectorShiftCompare34 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UsraVector.witness rfl okVectorShiftCompare35 ?_
  exact CheckedFaults.nil

end
end IsaWitness.Std.Cycle.Proof

