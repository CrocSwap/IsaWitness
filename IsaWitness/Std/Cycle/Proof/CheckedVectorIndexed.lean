/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
public import IsaWitness.Std.Cycle.Proof.FaultOrderPairSpec
import all IsaWitness.Std.Kit.FieldReadyBtiStep

open IsaWitness.Std.Forms.VectorArithmetic
open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] def indexOfVectorIndexed {f : Form} (_ : FormWitness f) : Form := f

private theorem okVectorIndexed0 : StaticFaultForm Forms.VectorArithmetic.SmullElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (SmullElement.exec.prog x)
    simp only [SmullElement.exec, IndexedMultiplyLongForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

private theorem okVectorIndexed1 : StaticFaultForm Forms.VectorArithmetic.UmullElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (UmullElement.exec.prog x)
    simp only [UmullElement.exec, IndexedMultiplyLongForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

private theorem okVectorIndexed2 : StaticFaultForm Forms.VectorArithmetic.SmlalElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (SmlalElement.exec.prog x)
    simp only [SmlalElement.exec, IndexedMultiplyLongForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

private theorem okVectorIndexed3 : StaticFaultForm Forms.VectorArithmetic.SmlslElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (SmlslElement.exec.prog x)
    simp only [SmlslElement.exec, IndexedMultiplyLongForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

private theorem okVectorIndexed4 : StaticFaultForm Forms.VectorArithmetic.UmlalElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (UmlalElement.exec.prog x)
    simp only [UmlalElement.exec, IndexedMultiplyLongForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

private theorem okVectorIndexed5 : StaticFaultForm Forms.VectorArithmetic.UmlslElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (UmlslElement.exec.prog x)
    simp only [UmlslElement.exec, IndexedMultiplyLongForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

private theorem okVectorIndexed6 : StaticFaultForm Forms.VectorArithmetic.MulElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (MulElement.exec.prog x)
    simp only [MulElement.exec, IndexedMultiplyForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

private theorem okVectorIndexed7 : StaticFaultForm Forms.VectorArithmetic.MlaElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (MlaElement.exec.prog x)
    simp only [MlaElement.exec, IndexedMultiplyAccumulateForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

private theorem okVectorIndexed8 : StaticFaultForm Forms.VectorArithmetic.MlsElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    change FaultOrder (MlsElement.exec.prog x)
    simp only [MlsElement.exec, IndexedMultiplyAccumulateForms.execFor]
    split
    · exact FaultOrder.fail
    · apply FaultOrder.vector⟩

@[expose] noncomputable def formsVectorIndexed : List Form :=
  [indexOfVectorIndexed Forms.VectorArithmetic.SmullElement.witness,
   indexOfVectorIndexed Forms.VectorArithmetic.UmullElement.witness,
   indexOfVectorIndexed Forms.VectorArithmetic.SmlalElement.witness,
   indexOfVectorIndexed Forms.VectorArithmetic.SmlslElement.witness,
   indexOfVectorIndexed Forms.VectorArithmetic.UmlalElement.witness,
   indexOfVectorIndexed Forms.VectorArithmetic.UmlslElement.witness,
   indexOfVectorIndexed Forms.VectorArithmetic.MulElement.witness,
   indexOfVectorIndexed Forms.VectorArithmetic.MlaElement.witness,
   indexOfVectorIndexed Forms.VectorArithmetic.MlsElement.witness]

theorem checkedVectorIndexed : CheckedFaults formsVectorIndexed := by
  refine CheckedFaults.cons Forms.VectorArithmetic.SmullElement.witness rfl okVectorIndexed0 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UmullElement.witness rfl okVectorIndexed1 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SmlalElement.witness rfl okVectorIndexed2 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SmlslElement.witness rfl okVectorIndexed3 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UmlalElement.witness rfl okVectorIndexed4 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UmlslElement.witness rfl okVectorIndexed5 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.MulElement.witness rfl okVectorIndexed6 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.MlaElement.witness rfl okVectorIndexed7 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.MlsElement.witness rfl okVectorIndexed8 ?_
  exact CheckedFaults.nil

end
end IsaWitness.Std.Cycle.Proof

