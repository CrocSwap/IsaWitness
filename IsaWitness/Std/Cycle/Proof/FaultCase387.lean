/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CalculationExit
public import IsaWitness.Std.Cycle.Proof.QuietFormReturn
public import IsaWitness.Std.Cycle.Proof.FaultCases
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
public import IsaWitness.Std.Cycle.Proof.CheckedVectorLogic
public import IsaWitness.Std.Cycle.Proof.DirectErrorCall
public import IsaWitness.Std.Cycle.Proof.SimpleErrorForm
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Std.Cycle.Proof.ErrorQuietSets
public import IsaWitness.Std.Cycle.Proof.FormErrorProjection
public import IsaWitness.Std.Cycle.Proof.S3CensusInventoryV2
public import IsaWitness.Std.Cycle.Proof.S3CensusSlowV2Proved
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
import all IsaWitness.Std.Cycle.Proof.S3FormInst
import all IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun
public import IsaWitness.Std.Cycle.Proof.RaiseProjection
public import IsaWitness.Std.Cycle.Proof.OtherCycleRegs
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3SeeRetryFinal
import all IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.EntryExecCases
public import IsaWitness.Std.Cycle.Proof.RetryTailProjection
public import IsaWitness.Std.Release.Premises.SvcHost
import all IsaWitness.Std.Cycle.Stmt.S3ScopedV1
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScopedCfgDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}


@[expose] def AccessForm {f : Form} (w : FormWitness f) : Prop :=
  ∀ {W : Footprint} {x : State}, Loc.bInt .SEE ∈ W → W.Pairwise Exception.Disj →
    ∀ cs ∈ w.spec.cases, ∀ (R : Type) [SailReal R] [SailReal.Laws R] a,
      AccessExit W x (cs.prog R a)

@[expose] def CheckedAccess (fs : List Form) : Prop :=
  ∀ f ∈ fs, ∀ w : FormWitness f, fullInventory f = some w → AccessForm w

theorem CheckedAccess.nil : CheckedAccess [] := fun _ h => nomatch h

theorem CheckedAccess.cons {f : Form} {w : FormWitness f} {fs : List Form}
    (eq : fullInventory f = some w) (h : AccessForm w) (rest : CheckedAccess fs) :
    CheckedAccess (f :: fs) := by
  intro g hg v hv
  rcases List.mem_cons.mp hg with rfl | tail
  · obtain rfl := Option.some.inj (eq.symm.trans hv)
    exact h
  · exact rest _ tail _ hv

theorem CheckedAccess.append {fs gs : List Form} (a : CheckedAccess fs) (b : CheckedAccess gs) :
    CheckedAccess (fs ++ gs) :=
  fun f h => (List.mem_append.mp h).elim (a f) (b f)

-- CORE: instantiate the scoped call evidence and SEE retry invariant at the actual form.
theorem AccessForm.at_case (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (h : AccessForm d.witness) : FormExitFP (cs.prog real d.fields) sX r := by
  have canon := H.invCanon _ _ d.inInv
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  have hd : (censusWritesFp d.witness).Pairwise Exception.Disj := cen.1.2.2.2.1
  exact h (x := sX) List.mem_insert_self hd cs form.1 real d.fields _ scope r trivial
    (formGapCtx H reach form).2

theorem otherFormRegsFP_of_remaining (H : S3Hyp inv s c acc)
    (remaining : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
      ¬ AccessForm d.witness → ¬ StaticFaultForm d.witness → ¬ SimpleErrorForm d.witness →
      ¬ (d.witness.effects.calls = [] ∧ d.witness.effects.raises = false) →
      d.form ∉ integerForms ++ formsVectorLogic → FormExitFP (cs.prog real d.fields) sX r) :
    OtherFormRegsFP real inv s := by
  intro f x dr w r d cs reach form args
  by_cases ha : AccessForm d.witness
  · exact AccessForm.at_case H reach form args ha
  by_cases hs : StaticFaultForm d.witness
  · exact (exactFormExit_of_case H.toS3HypBase reach form args (.inr (hs.at_case H reach form))).fp
  by_cases h : SimpleErrorForm d.witness
  · exact (exactFormExit_of_case H.toS3HypBase reach form args
      (.inl (h.at_case (d := d) H.toS3HypBase form.1))).fp
  by_cases hq : d.witness.effects.calls = [] ∧ d.witness.effects.raises = false
  · exact (exactFormExit_of_case H.toS3HypBase reach form args
      (.inl (.inl (quietForm_return H.toS3HypBase (d := d) hq.1 hq.2 form.1)))).fp
  by_cases hc : d.form ∈ integerForms ++ formsVectorLogic
  · exact (exactFormExit_of_checked H reach form args hc).fp
  exact remaining f x dr w r d cs reach form args ha hs h hq hc

end
end IsaWitness.Std.Cycle.Proof

