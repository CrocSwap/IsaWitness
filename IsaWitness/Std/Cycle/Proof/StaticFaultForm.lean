/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.VectorFaultOrder
public import IsaWitness.Std.Cycle.Proof.FormGapCtx
public import IsaWitness.Std.Cycle.Proof.CheckedInteger
public import IsaWitness.Std.Cycle.Proof.CheckedLogic
public import IsaWitness.Std.Cycle.Proof.CheckedAddSub
import all IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] noncomputable def integerForms := formsAddSub ++ formsLogic ++ formsInteger

theorem checkedIntegerForms : CheckedForms integerForms :=
  CheckedForms.append (CheckedForms.append checkedAddSub checkedLogic) checkedInteger

@[expose] def StaticFaultForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ nonDirect w.effects.calls, k ∈ simpleKinds) ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)

/-- Indexed by forms so the list can be used to prune the remaining case split. -/
@[expose] def CheckedFaults (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → StaticFaultForm w

theorem CheckedFaults.nil : CheckedFaults [] := fun _ h => nomatch h

-- CORE: the inventory selects one witness, including its dependent field type.
theorem CheckedFaults.cons {f : Form} (w : FormWitness f) {fs : List Form}
    (eq : fullInventory f = some w) (h : StaticFaultForm w) (rest : CheckedFaults fs) :
    CheckedFaults (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

theorem CheckedFaults.append {fs gs : List Form} (a : CheckedFaults fs) (b : CheckedFaults gs) :
    CheckedFaults (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

-- CORE: specialize the ordering evidence before using the original decode
-- context. The form may be the target of a SEE retry.
theorem StaticFaultForm.at_case {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {real : Type} [SailReal real] [SailReal.Laws real]
    {sF x r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields} (h : StaticFaultForm d.witness)
    (H : S3Hyp inv s c acc) (reach : ReachExec s sF x drawn w) (form : ExecForm real inv w x r d cs) :
    FaultCase real x r d cs := by
  have safe := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ (H.invCanon _ _ d.inInv) real cs form.1 d.fields
  have order := h.2 cs form.1 real d.fields
  exact ⟨(formGapCtx H reach form).2, order.2 _, order.1.quiet safe,
    ErrorCalls.subset (simpleErrorCalls _ _) h.1⟩

theorem static_and : StaticFaultForm Forms.VectorLogical.And.witness :=
  ⟨by decide +kernel, by apply FaultOrder.cases; intro x; apply FaultOrder.vector⟩

end
end IsaWitness.Std.Cycle.Proof

