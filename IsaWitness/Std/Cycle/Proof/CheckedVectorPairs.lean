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

@[expose] def indexOfVectorPairs {f : Form} (_ : FormWitness f) : Form := f

private theorem okVectorPairs0 : StaticFaultForm Forms.VectorArithmetic.Uadalp.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs1 : StaticFaultForm Forms.VectorArithmetic.Uaddlv.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs2 : StaticFaultForm Forms.VectorArithmetic.SmlalVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs3 : StaticFaultForm Forms.VectorArithmetic.SmlslVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs4 : StaticFaultForm Forms.VectorArithmetic.UmlalVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs5 : StaticFaultForm Forms.VectorArithmetic.UmlslVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs6 : StaticFaultForm Forms.VectorArithmetic.Saddl.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs7 : StaticFaultForm Forms.VectorArithmetic.Uaddw.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs8 : StaticFaultForm Forms.VectorArithmetic.Ssubl.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs9 : StaticFaultForm Forms.VectorArithmetic.Uaddl.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs10 : StaticFaultForm Forms.VectorArithmetic.Usubl.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs11 : StaticFaultForm Forms.VectorArithmetic.Saddw.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs12 : StaticFaultForm Forms.VectorArithmetic.Ssubw.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs13 : StaticFaultForm Forms.VectorArithmetic.Usubw.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs14 : StaticFaultForm Forms.VectorArithmetic.Cmhs.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs15 : StaticFaultForm Forms.VectorArithmetic.SabaVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs16 : StaticFaultForm Forms.VectorArithmetic.SabdVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs17 : StaticFaultForm Forms.VectorArithmetic.UabaVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs18 : StaticFaultForm Forms.VectorArithmetic.UabdVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs19 : StaticFaultForm Forms.VectorArithmetic.SmullVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs20 : StaticFaultForm Forms.VectorArithmetic.UmullVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs21 : StaticFaultForm Forms.VectorArithmetic.Sminv.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs22 : StaticFaultForm Forms.VectorArithmetic.Umaxp.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs23 : StaticFaultForm Forms.VectorArithmetic.CmeqZero.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs24 : StaticFaultForm Forms.VectorArithmetic.AddpScalar.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs25 : StaticFaultForm Forms.VectorArithmetic.Shll.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs26 : StaticFaultForm Forms.VectorArithmetic.ShaddVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs27 : StaticFaultForm Forms.VectorArithmetic.UhaddVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs28 : StaticFaultForm Forms.VectorArithmetic.ShsubVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs29 : StaticFaultForm Forms.VectorArithmetic.UhsubVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs30 : StaticFaultForm Forms.VectorArithmetic.SrhaddVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs31 : StaticFaultForm Forms.VectorArithmetic.UrhaddVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs32 : StaticFaultForm Forms.VectorArithmetic.SmaxVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs33 : StaticFaultForm Forms.VectorArithmetic.SminVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs34 : StaticFaultForm Forms.VectorArithmetic.UmaxVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs35 : StaticFaultForm Forms.VectorArithmetic.UminVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs36 : StaticFaultForm Forms.VectorArithmetic.Xtn.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs37 : StaticFaultForm Forms.VectorArithmetic.Sshll.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs38 : StaticFaultForm Forms.VectorArithmetic.Uaddlp.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs39 : StaticFaultForm Forms.VectorArithmetic.AddpVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs40 : StaticFaultForm Forms.VectorArithmetic.MulVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs41 : StaticFaultForm Forms.VectorArithmetic.PmulVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs42 : StaticFaultForm Forms.VectorArithmetic.Saddlp.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs43 : StaticFaultForm Forms.VectorArithmetic.Ushl.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs44 : StaticFaultForm Forms.VectorArithmetic.Smaxv.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs45 : StaticFaultForm Forms.VectorArithmetic.Uminv.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs46 : StaticFaultForm Forms.VectorArithmetic.Saddlv.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs47 : StaticFaultForm Forms.VectorArithmetic.Uminp.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs48 : StaticFaultForm Forms.VectorArithmetic.Addv.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs49 : StaticFaultForm Forms.VectorArithmetic.Cmhi.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs50 : StaticFaultForm Forms.VectorArithmetic.Smaxp.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs51 : StaticFaultForm Forms.VectorArithmetic.SabalVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs52 : StaticFaultForm Forms.VectorArithmetic.SabdlVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs53 : StaticFaultForm Forms.VectorArithmetic.UabalVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs54 : StaticFaultForm Forms.VectorArithmetic.UabdlVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs55 : StaticFaultForm Forms.VectorArithmetic.CmeqReg.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs56 : StaticFaultForm Forms.VectorArithmetic.Sminp.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs57 : StaticFaultForm Forms.VectorArithmetic.Sadalp.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs58 : StaticFaultForm Forms.VectorArithmetic.Umaxv.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs59 : StaticFaultForm Forms.VectorArithmetic.CmltZero.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs60 : StaticFaultForm Forms.VectorArithmetic.Addhn.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs61 : StaticFaultForm Forms.VectorArithmetic.Raddhn.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs62 : StaticFaultForm Forms.VectorArithmetic.Rsubhn.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs63 : StaticFaultForm Forms.VectorArithmetic.Subhn.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs64 : StaticFaultForm Forms.VectorArithmetic.Ushll.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs65 : StaticFaultForm Forms.VectorArithmetic.ShlVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs66 : StaticFaultForm Forms.VectorArithmetic.CmgeZero.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs67 : StaticFaultForm Forms.VectorArithmetic.MlaVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs68 : StaticFaultForm Forms.VectorArithmetic.MlsVector.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

private theorem okVectorPairs69 : StaticFaultForm Forms.VectorArithmetic.Shrn.witness :=
  ⟨by decide +kernel, by (first | apply FaultOrder.cases | apply FaultOrder.fieldCases); intro x; apply FaultOrder.pairSpec⟩

@[expose] noncomputable def formsVectorPairs : List Form :=
  [indexOfVectorPairs Forms.VectorArithmetic.Uadalp.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Uaddlv.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SmlalVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SmlslVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UmlalVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UmlslVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Saddl.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Uaddw.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Ssubl.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Uaddl.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Usubl.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Saddw.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Ssubw.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Usubw.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Cmhs.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SabaVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SabdVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UabaVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UabdVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SmullVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UmullVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Sminv.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Umaxp.witness,
   indexOfVectorPairs Forms.VectorArithmetic.CmeqZero.witness,
   indexOfVectorPairs Forms.VectorArithmetic.AddpScalar.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Shll.witness,
   indexOfVectorPairs Forms.VectorArithmetic.ShaddVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UhaddVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.ShsubVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UhsubVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SrhaddVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UrhaddVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SmaxVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SminVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UmaxVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UminVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Xtn.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Sshll.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Uaddlp.witness,
   indexOfVectorPairs Forms.VectorArithmetic.AddpVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.MulVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.PmulVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Saddlp.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Ushl.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Smaxv.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Uminv.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Saddlv.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Uminp.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Addv.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Cmhi.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Smaxp.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SabalVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.SabdlVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UabalVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.UabdlVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.CmeqReg.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Sminp.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Sadalp.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Umaxv.witness,
   indexOfVectorPairs Forms.VectorArithmetic.CmltZero.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Addhn.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Raddhn.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Rsubhn.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Subhn.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Ushll.witness,
   indexOfVectorPairs Forms.VectorArithmetic.ShlVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.CmgeZero.witness,
   indexOfVectorPairs Forms.VectorArithmetic.MlaVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.MlsVector.witness,
   indexOfVectorPairs Forms.VectorArithmetic.Shrn.witness]

theorem checkedVectorPairs : CheckedFaults formsVectorPairs := by
  refine CheckedFaults.cons Forms.VectorArithmetic.Uadalp.witness rfl okVectorPairs0 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Uaddlv.witness rfl okVectorPairs1 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SmlalVector.witness rfl okVectorPairs2 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SmlslVector.witness rfl okVectorPairs3 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UmlalVector.witness rfl okVectorPairs4 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UmlslVector.witness rfl okVectorPairs5 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Saddl.witness rfl okVectorPairs6 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Uaddw.witness rfl okVectorPairs7 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Ssubl.witness rfl okVectorPairs8 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Uaddl.witness rfl okVectorPairs9 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Usubl.witness rfl okVectorPairs10 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Saddw.witness rfl okVectorPairs11 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Ssubw.witness rfl okVectorPairs12 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Usubw.witness rfl okVectorPairs13 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Cmhs.witness rfl okVectorPairs14 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SabaVector.witness rfl okVectorPairs15 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SabdVector.witness rfl okVectorPairs16 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UabaVector.witness rfl okVectorPairs17 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UabdVector.witness rfl okVectorPairs18 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SmullVector.witness rfl okVectorPairs19 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UmullVector.witness rfl okVectorPairs20 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Sminv.witness rfl okVectorPairs21 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Umaxp.witness rfl okVectorPairs22 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmeqZero.witness rfl okVectorPairs23 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.AddpScalar.witness rfl okVectorPairs24 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Shll.witness rfl okVectorPairs25 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.ShaddVector.witness rfl okVectorPairs26 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UhaddVector.witness rfl okVectorPairs27 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.ShsubVector.witness rfl okVectorPairs28 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UhsubVector.witness rfl okVectorPairs29 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SrhaddVector.witness rfl okVectorPairs30 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UrhaddVector.witness rfl okVectorPairs31 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SmaxVector.witness rfl okVectorPairs32 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SminVector.witness rfl okVectorPairs33 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UmaxVector.witness rfl okVectorPairs34 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UminVector.witness rfl okVectorPairs35 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Xtn.witness rfl okVectorPairs36 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Sshll.witness rfl okVectorPairs37 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Uaddlp.witness rfl okVectorPairs38 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.AddpVector.witness rfl okVectorPairs39 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.MulVector.witness rfl okVectorPairs40 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.PmulVector.witness rfl okVectorPairs41 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Saddlp.witness rfl okVectorPairs42 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Ushl.witness rfl okVectorPairs43 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Smaxv.witness rfl okVectorPairs44 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Uminv.witness rfl okVectorPairs45 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Saddlv.witness rfl okVectorPairs46 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Uminp.witness rfl okVectorPairs47 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Addv.witness rfl okVectorPairs48 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Cmhi.witness rfl okVectorPairs49 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Smaxp.witness rfl okVectorPairs50 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SabalVector.witness rfl okVectorPairs51 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SabdlVector.witness rfl okVectorPairs52 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UabalVector.witness rfl okVectorPairs53 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UabdlVector.witness rfl okVectorPairs54 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmeqReg.witness rfl okVectorPairs55 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Sminp.witness rfl okVectorPairs56 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Sadalp.witness rfl okVectorPairs57 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Umaxv.witness rfl okVectorPairs58 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmltZero.witness rfl okVectorPairs59 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Addhn.witness rfl okVectorPairs60 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Raddhn.witness rfl okVectorPairs61 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Rsubhn.witness rfl okVectorPairs62 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Subhn.witness rfl okVectorPairs63 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Ushll.witness rfl okVectorPairs64 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.ShlVector.witness rfl okVectorPairs65 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.CmgeZero.witness rfl okVectorPairs66 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.MlaVector.witness rfl okVectorPairs67 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.MlsVector.witness rfl okVectorPairs68 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Shrn.witness rfl okVectorPairs69 ?_
  exact CheckedFaults.nil

end
end IsaWitness.Std.Cycle.Proof

