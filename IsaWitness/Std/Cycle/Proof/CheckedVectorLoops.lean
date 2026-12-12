/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
public import IsaWitness.Std.Cycle.Proof.FaultOrderPairSpec
import all IsaWitness.Std.Kit.FieldReadyBtiStep

public import IsaWitness.Std.Cycle.Proof.PairFaultOrder
import all IsaWitness.Std.Kit.RealBtiStep.Defs
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer
open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

namespace FaultOrder
-- CORE: specialize the BTI case to its carrier before invoking the ordinary case proof.
theorem carrierCases {F : Type} (E : RealBtiStep.ExecSpec F) (see : Int) (ks : List Nat)
    (h : ∀ (real : Type) [SailReal real] x, FaultOrder (E.prog real x)) :
    ∀ cs ∈ RealBtiStep.cases E see ks, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [RealBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact FaultOrder.cases (E.forCarrier real) see ks (h real) _ (List.Mem.head _) real x
  · exact FaultOrder.cases (E.forCarrier real) see ks (h real) _ (List.Mem.tail _ (List.Mem.head _)) real x
end FaultOrder

@[expose] def indexOfVectorLoops {f : Form} (_ : FormWitness f) : Form := f

private theorem okVectorLoops0 : StaticFaultForm Forms.VectorArithmetic.SdotVector.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases
    intro b x
    apply FaultOrder.guarded
    · apply FaultOrder.closed.test
      · apply FaultOrder.eod
        apply FaultOrder.adv
        refine FaultOrder.peek fun _ => FaultOrder.peek fun _ => FaultOrder.peek fun _ => ?_
        apply RangeTransfer.program_property FaultOrder
        · intro i a k hk
          exact FaultOrder.closed.bump (FaultOrder.closed.bump (hk _))
        · intro a
          apply FaultOrder.writeV
      · exact FaultOrder.eod b FaultOrder.fail
    · exact FaultOrder.eod b FaultOrder.fail⟩

private theorem okVectorLoops1 : StaticFaultForm Forms.VectorArithmetic.UdotVector.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases
    intro b x
    apply FaultOrder.guarded
    · apply FaultOrder.closed.test
      · apply FaultOrder.eod
        apply FaultOrder.adv
        refine FaultOrder.peek fun _ => FaultOrder.peek fun _ => FaultOrder.peek fun _ => ?_
        apply RangeTransfer.program_property FaultOrder
        · intro i a k hk
          exact FaultOrder.closed.bump (FaultOrder.closed.bump (hk _))
        · intro a
          apply FaultOrder.writeV
      · exact FaultOrder.eod b FaultOrder.fail
    · exact FaultOrder.eod b FaultOrder.fail⟩

private theorem okVectorLoops2 : StaticFaultForm Forms.VectorArithmetic.SdotElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases
    intro b x
    apply FaultOrder.guarded
    · apply FaultOrder.closed.test
      · apply FaultOrder.eod
        apply FaultOrder.adv
        refine FaultOrder.peek fun _ => FaultOrder.peek fun _ => FaultOrder.peek fun _ => ?_
        apply RangeTransfer.program_property FaultOrder
        · intro i a k hk
          exact FaultOrder.closed.bump (FaultOrder.closed.bump (hk _))
        · intro a
          apply FaultOrder.writeV
      · exact FaultOrder.eod b FaultOrder.fail
    · exact FaultOrder.eod b FaultOrder.fail⟩

private theorem okVectorLoops3 : StaticFaultForm Forms.VectorArithmetic.UdotElement.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.eodCases
    intro b x
    apply FaultOrder.guarded
    · apply FaultOrder.closed.test
      · apply FaultOrder.eod
        apply FaultOrder.adv
        refine FaultOrder.peek fun _ => FaultOrder.peek fun _ => FaultOrder.peek fun _ => ?_
        apply RangeTransfer.program_property FaultOrder
        · intro i a k hk
          exact FaultOrder.closed.bump (FaultOrder.closed.bump (hk _))
        · intro a
          apply FaultOrder.writeV
      · exact FaultOrder.eod b FaultOrder.fail
    · exact FaultOrder.eod b FaultOrder.fail⟩

private theorem okVectorLoops4 : StaticFaultForm Forms.VectorArithmetic.Urecpe.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.carrierCases
    intro real _ x
    apply FaultOrder.guarded
    · exact FaultOrder.fail
    · apply FaultOrder.adv
      refine FaultOrder.peek fun _ => FaultOrder.choice fun _ => FaultOrder.closed.bump ?_
      apply RangeTransfer.program_property FaultOrder
      · intro i a k hk
        apply FaultOrder.closed.bumps
        exact hk _
      · intro a
        apply FaultOrder.writeV⟩

private theorem okVectorLoops5 : StaticFaultForm Forms.VectorArithmetic.Ursqrte.witness :=
  ⟨by decide +kernel, by
    apply FaultOrder.carrierCases
    intro real _ x
    apply FaultOrder.guarded
    · exact FaultOrder.fail
    · apply FaultOrder.adv
      refine FaultOrder.peek fun _ => FaultOrder.choice fun _ => FaultOrder.closed.bump ?_
      apply RangeTransfer.program_property FaultOrder
      · intro i a k hk
        apply FaultOrder.closed.bumps
        exact hk _
      · intro a
        apply FaultOrder.writeV⟩

@[expose] noncomputable def formsVectorLoops : List Form :=
  [indexOfVectorLoops Forms.VectorArithmetic.SdotVector.witness,
   indexOfVectorLoops Forms.VectorArithmetic.UdotVector.witness,
   indexOfVectorLoops Forms.VectorArithmetic.SdotElement.witness,
   indexOfVectorLoops Forms.VectorArithmetic.UdotElement.witness,
   indexOfVectorLoops Forms.VectorArithmetic.Urecpe.witness,
   indexOfVectorLoops Forms.VectorArithmetic.Ursqrte.witness]

theorem checkedVectorLoops : CheckedFaults formsVectorLoops := by
  refine CheckedFaults.cons Forms.VectorArithmetic.SdotVector.witness rfl okVectorLoops0 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UdotVector.witness rfl okVectorLoops1 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.SdotElement.witness rfl okVectorLoops2 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.UdotElement.witness rfl okVectorLoops3 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Urecpe.witness rfl okVectorLoops4 ?_
  refine CheckedFaults.cons Forms.VectorArithmetic.Ursqrte.witness rfl okVectorLoops5 ?_
  exact CheckedFaults.nil

end
end IsaWitness.Std.Cycle.Proof

