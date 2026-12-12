/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.VectorFaultOrder
public import IsaWitness.Std.Kit.FieldReadyBtiStep
import all IsaWitness.Std.Kit.FieldReadyBtiStep.Defs
import all IsaWitness.Std.Model.BtiStep
open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof.FaultOrder
set_option autoImplicit false
public section

-- CORE: the case tags are identical even though the draw list depends on the fields.
theorem fieldCases {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : F → List Nat)
    (h : ∀ x, FaultOrder (E.prog x)) : ∀ cs ∈ FieldReadyBtiStep.cases E see ks,
      ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x) := by
  intro cs hc real _ x
  simp only [FieldReadyBtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact FaultOrder.cases E see (ks x) h (BtiStep.caseOff E see (ks x)) (by simp [BtiStep.cases]) real x
  · exact FaultOrder.cases E see (ks x) h (BtiStep.caseOn E see (ks x)) (by simp [BtiStep.cases]) real x

theorem guarded {c : Prop} [Decidable c] {t e : Prog} (ht : FaultOrder t) (he : FaultOrder e) :
    FaultOrder (if c then t else e) := by split <;> assumption

end
end IsaWitness.Std.Cycle.Proof.FaultOrder

