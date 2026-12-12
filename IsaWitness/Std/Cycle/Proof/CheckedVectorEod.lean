/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
public import IsaWitness.Std.Cycle.Proof.FaultOrderPairSpec
public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
import all IsaWitness.Std.Kit.FeatureProgram

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] def indexOfVectorEod {f : Form} (_ : FormWitness f) : Form := f

private theorem okVectorEod0 : StaticFaultForm Forms.VectorArithmetic.Smmla.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases
    intro b x
    apply FaultOrder.closed.test
    · apply FaultOrder.closed.bumps
      apply FaultOrder.eod
      apply FaultOrder.pairSpec
    · exact FaultOrder.eod b FaultOrder.fail⟩

private theorem okVectorEod1 : StaticFaultForm Forms.VectorArithmetic.Ummla.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases
    intro b x
    apply FaultOrder.closed.test
    · apply FaultOrder.closed.bumps
      apply FaultOrder.eod
      apply FaultOrder.pairSpec
    · exact FaultOrder.eod b FaultOrder.fail⟩

private theorem okVectorEod2 : StaticFaultForm Forms.VectorArithmetic.Usmmla.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases
    intro b x
    apply FaultOrder.closed.test
    · apply FaultOrder.closed.bumps
      apply FaultOrder.eod
      apply FaultOrder.pairSpec
    · exact FaultOrder.eod b FaultOrder.fail⟩

private theorem okVectorEod3 : StaticFaultForm Forms.VectorArithmetic.Rshrn.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases
    intro b x
    apply FaultOrder.guarded
    · exact FaultOrder.fail
    · apply FaultOrder.eod
      apply FaultOrder.pairSpec⟩

private theorem okVectorEod4 : StaticFaultForm Forms.VectorArithmetic.SudotElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    apply FaultOrder.closed.test
    · apply FaultOrder.pairSpec
    · exact FaultOrder.fail⟩

private theorem okVectorEod5 : StaticFaultForm Forms.VectorArithmetic.UsdotElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    apply FaultOrder.closed.test
    · apply FaultOrder.pairSpec
    · exact FaultOrder.fail⟩

private theorem okVectorEod6 : StaticFaultForm Forms.VectorArithmetic.UsdotVector.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.cases
    intro x
    apply FaultOrder.closed.test
    · apply FaultOrder.pairSpec
    · exact FaultOrder.fail⟩

@[expose] noncomputable def formsVectorEod : List Form :=
  [indexOfVectorEod Forms.VectorArithmetic.Smmla.witness,
   indexOfVectorEod Forms.VectorArithmetic.Ummla.witness,
   indexOfVectorEod Forms.VectorArithmetic.Usmmla.witness,
   indexOfVectorEod Forms.VectorArithmetic.Rshrn.witness,
   indexOfVectorEod Forms.VectorArithmetic.SudotElement.witness,
   indexOfVectorEod Forms.VectorArithmetic.UsdotElement.witness,
   indexOfVectorEod Forms.VectorArithmetic.UsdotVector.witness]

theorem checkedVectorEod : CheckedFaults formsVectorEod := by
  refine CheckedFaults.cons Forms.VectorArithmetic.Smmla.witness rfl okVectorEod0 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Ummla.witness rfl okVectorEod1 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Usmmla.witness rfl okVectorEod2 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Rshrn.witness rfl okVectorEod3 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SudotElement.witness rfl okVectorEod4 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UsdotElement.witness rfl okVectorEod5 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UsdotVector.witness rfl okVectorEod6 ?_
  exact CheckedFaults.nil

end
end IsaWitness.Std.Cycle.Proof

