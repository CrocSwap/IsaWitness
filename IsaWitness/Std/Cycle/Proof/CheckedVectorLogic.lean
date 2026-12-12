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

@[expose] def indexOfVectorLogic {f : Form} (_ : FormWitness f) : Form := f

private theorem okVectorLogic0 : StaticFaultForm Forms.VectorLogical.And.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic1 : StaticFaultForm Forms.VectorLogical.BicReg.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic2 : StaticFaultForm Forms.VectorLogical.Orn.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic3 : StaticFaultForm Forms.VectorLogical.OrrReg.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic4 : StaticFaultForm Forms.VectorLogical.BicImm.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic5 : StaticFaultForm Forms.VectorLogical.Movi.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic6 : StaticFaultForm Forms.VectorLogical.Mvni.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic7 : StaticFaultForm Forms.VectorLogical.OrrImm.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic8 : StaticFaultForm Forms.VectorLogical.Bif.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic9 : StaticFaultForm Forms.VectorLogical.Bit.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic10 : StaticFaultForm Forms.VectorLogical.Bsl.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic11 : StaticFaultForm Forms.VectorLogical.Eor.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic12 : StaticFaultForm Forms.VectorPermute.Ext.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic13 : StaticFaultForm Forms.VectorLogical.Not.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic14 : StaticFaultForm Forms.VectorPermute.Trn1.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic15 : StaticFaultForm Forms.VectorPermute.Trn2.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic16 : StaticFaultForm Forms.VectorPermute.Uzp1.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic17 : StaticFaultForm Forms.VectorPermute.Uzp2.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic18 : StaticFaultForm Forms.VectorPermute.Zip1.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

private theorem okVectorLogic19 : StaticFaultForm Forms.VectorPermute.Zip2.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; first | apply FaultOrder.vector | (apply FaultOrder.guarded; (· apply FaultOrder.vector); exact FaultOrder.fail)⟩

@[expose] noncomputable def formsVectorLogic : List Form :=
  [indexOfVectorLogic Forms.VectorLogical.And.witness,
   indexOfVectorLogic Forms.VectorLogical.BicReg.witness,
   indexOfVectorLogic Forms.VectorLogical.Orn.witness,
   indexOfVectorLogic Forms.VectorLogical.OrrReg.witness,
   indexOfVectorLogic Forms.VectorLogical.BicImm.witness,
   indexOfVectorLogic Forms.VectorLogical.Movi.witness,
   indexOfVectorLogic Forms.VectorLogical.Mvni.witness,
   indexOfVectorLogic Forms.VectorLogical.OrrImm.witness,
   indexOfVectorLogic Forms.VectorLogical.Bif.witness,
   indexOfVectorLogic Forms.VectorLogical.Bit.witness,
   indexOfVectorLogic Forms.VectorLogical.Bsl.witness,
   indexOfVectorLogic Forms.VectorLogical.Eor.witness,
   indexOfVectorLogic Forms.VectorPermute.Ext.witness,
   indexOfVectorLogic Forms.VectorLogical.Not.witness,
   indexOfVectorLogic Forms.VectorPermute.Trn1.witness,
   indexOfVectorLogic Forms.VectorPermute.Trn2.witness,
   indexOfVectorLogic Forms.VectorPermute.Uzp1.witness,
   indexOfVectorLogic Forms.VectorPermute.Uzp2.witness,
   indexOfVectorLogic Forms.VectorPermute.Zip1.witness,
   indexOfVectorLogic Forms.VectorPermute.Zip2.witness]

theorem checkedVectorLogic : CheckedFaults formsVectorLogic := by
  refine CheckedFaults.cons Forms.VectorLogical.And.witness rfl okVectorLogic0 ?_
  refine CheckedFaults.cons Forms.VectorLogical.BicReg.witness rfl okVectorLogic1 ?_
  refine CheckedFaults.cons Forms.VectorLogical.Orn.witness rfl okVectorLogic2 ?_
  refine CheckedFaults.cons Forms.VectorLogical.OrrReg.witness rfl okVectorLogic3 ?_
  refine CheckedFaults.cons Forms.VectorLogical.BicImm.witness rfl okVectorLogic4 ?_
  refine CheckedFaults.cons Forms.VectorLogical.Movi.witness rfl okVectorLogic5 ?_
  refine CheckedFaults.cons Forms.VectorLogical.Mvni.witness rfl okVectorLogic6 ?_
  refine CheckedFaults.cons Forms.VectorLogical.OrrImm.witness rfl okVectorLogic7 ?_
  refine CheckedFaults.cons Forms.VectorLogical.Bif.witness rfl okVectorLogic8 ?_
  refine CheckedFaults.cons Forms.VectorLogical.Bit.witness rfl okVectorLogic9 ?_
  refine CheckedFaults.cons Forms.VectorLogical.Bsl.witness rfl okVectorLogic10 ?_
  refine CheckedFaults.cons Forms.VectorLogical.Eor.witness rfl okVectorLogic11 ?_
  refine CheckedFaults.cons Forms.VectorPermute.Ext.witness rfl okVectorLogic12 ?_
  refine CheckedFaults.cons Forms.VectorLogical.Not.witness rfl okVectorLogic13 ?_
  refine CheckedFaults.cons Forms.VectorPermute.Trn1.witness rfl okVectorLogic14 ?_
  refine CheckedFaults.cons Forms.VectorPermute.Trn2.witness rfl okVectorLogic15 ?_
  refine CheckedFaults.cons Forms.VectorPermute.Uzp1.witness rfl okVectorLogic16 ?_
  refine CheckedFaults.cons Forms.VectorPermute.Uzp2.witness rfl okVectorLogic17 ?_
  refine CheckedFaults.cons Forms.VectorPermute.Zip1.witness rfl okVectorLogic18 ?_
  refine CheckedFaults.cons Forms.VectorPermute.Zip2.witness rfl okVectorLogic19 ?_
  exact CheckedFaults.nil

end
end IsaWitness.Std.Cycle.Proof

