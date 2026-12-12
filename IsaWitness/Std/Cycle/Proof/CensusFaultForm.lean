/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CensusErrorCalls
public import IsaWitness.Std.Cycle.Proof.FaultCase387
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

@[expose] def CensusFaultForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∉ [CallKind.sys, .userSys, .sysInstr128,
    .timedWait, .callSupervisor, .checkSupervisorTrap]) ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, FaultOrder (cs.prog real x)

/-- Indexed by forms so the list can be used to prune the remaining case split. -/
@[expose] def CheckedCensus (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → CensusFaultForm w

theorem CheckedCensus.nil : CheckedCensus [] := fun _ h => nomatch h

-- CORE: the inventory selects one witness, including its dependent field type.
theorem CheckedCensus.cons {f : Form} (w : FormWitness f) {fs : List Form}
    (eq : fullInventory f = some w) (h : CensusFaultForm w) (rest : CheckedCensus fs) :
    CheckedCensus (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

theorem CheckedCensus.append {fs gs : List Form} (a : CheckedCensus fs) (b : CheckedCensus gs) :
    CheckedCensus (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

-- CORE: specialize the ordering evidence before using the original decode
-- context. The form may be the target of a SEE retry.
theorem CensusFaultForm.at_case {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {real : Type} [SailReal real] [SailReal.Laws real]
    {sF x r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields} (h : CensusFaultForm d.witness)
    (H : S3Hyp inv s c acc) (reach : ReachExec s sF x drawn w) (form : ExecForm real inv w x r d cs) :
    FaultCase real x r d cs := by
  have safe := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ (H.invCanon _ _ d.inInv) real cs form.1 d.fields
  have order := h.2 cs form.1 real d.fields
  exact ⟨(formGapCtx H reach form).2, order.2 _, order.1.quiet safe,
    censusErrorCalls_nonDirect d H reach h.1⟩

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem CensusFaultForm.exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (h : CensusFaultForm d.witness) : FormExitFP (cs.prog real d.fields) sX r := by
  exact (exactFormExit_of_case H.toS3HypBase reach form args (.inr (h.at_case H reach form))).fp

end
end IsaWitness.Std.Cycle.Proof

