/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Step.VectorLengthAgreementDefs
import IsaWitness.ModelIface.Step.VectorLengthAgreementDefs

/-! Agreement for the model’s exact streaming and non-streaming vector-length queries. -/

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 900000

@[expose] public section

open Regime SimdAccess

theorem implAgreementClosed : ClosedRL (Agree implVectorReads) @ImplAgreement :=
  actionRequires_closed implVectorReads

private theorem int_agree {V : List Loc} {a b : Regs} (ha : Agree V a b)
    (bank : Bank_Int) (has : Loc.bInt bank ∈ V) :
    (Regs.ref_Int bank).get a = (Regs.ref_Int bank).get b := by
  have copy := ha (.bInt bank) has
  have h := congrArg (fun r : Regs => (Regs.ref_Int bank).get r) copy
  simpa [Loc.copy, Regs.ref_Int, regmap_set_get] using h

open IsaWitness.Std.SimdAccess

macro "impl_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact agree_features ha (by decide)
  | exact int_agree ha .«__max_implemented_sveveclen» (by decide)
  | exact int_agree ha .«__max_implemented_smeveclen» (by decide)))

macro "impl_step" : tactic => `(tactic| repeat'
  first
  | rl_heads implAgreementClosed resolving impl_read
  | ev_known ImplAuto
  | rl_prims implAgreementClosed resolving impl_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

#prop_gen ArmFull.Functions.ImplementedSVEVectorLength ImplAgreement ImplAuto by impl_step
#prop_gen ArmFull.Functions.ImplementedSMEVectorLength ImplAgreement ImplAuto by impl_step

theorem monoidLengthGeneral {V : List Loc} (reads : ∀ l ∈ implVectorReads, l ∈ V)
    (n : Int) : ActionAgreement V SameNonRegs (ImplementedSVEVectorLength n) :=
  actionRequires_run (ImplAuto.ArmFull.Functions.ImplementedSVEVectorLength n) reads

open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

theorem lengthAgreementClosed : ClosedRL (Agree lengthReads) @LengthAgreement :=
  actionRequires_closed lengthReads

private theorem useLenReads {V : List Loc} (h : ∀ l ∈ lengthReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))

private theorem useImplReads {V : List Loc} (h : ∀ l ∈ lengthReads, l ∈ V) :
    ∀ l ∈ implVectorReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_right _ m))

private theorem usePStateReads {V : List Loc} (h : ∀ l ∈ lengthReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)))

theorem LengthAuto.ArmFull.Functions.ImplementedSVEVectorLength (n : Int) :
    LengthAgreement (ImplementedSVEVectorLength n) := by
  show ActionRequires lengthReads _
  unfold ActionRequires
  intro V mem
  exact actionRequires_run (ImplAuto.ArmFull.Functions.ImplementedSVEVectorLength n)
      (useImplReads mem)

theorem LengthAuto.ArmFull.Functions.ImplementedSMEVectorLength (n : Int) :
    LengthAgreement (ImplementedSMEVectorLength n) := by
  show ActionRequires lengthReads _
  unfold ActionRequires
  intro V mem
  exact actionRequires_run (ImplAuto.ArmFull.Functions.ImplementedSMEVectorLength n)
      (useImplReads mem)

theorem LengthAuto.ArmFull.Functions.IsInHost (u : Unit) : LengthAgreement (IsInHost u) := by
  cases u
  show ActionRequires lengthReads _
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useLenReads mem)

theorem LengthAuto.ArmFull.Functions.EL2Enabled (u : Unit) : LengthAgreement (EL2Enabled u) := by
  cases u
  show ActionRequires lengthReads _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useLenReads mem)

theorem LengthAuto.ArmFull.Functions.HaveEL (el : BitVec 2) : LengthAgreement (HaveEL el) := by
  show ActionRequires lengthReads _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useLenReads mem) el

theorem LengthAuto.ArmFull.Functions.HaveSME (u : Unit) : LengthAgreement (HaveSME u) := by
  cases u
  show ActionRequires lengthReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_SME

macro "length_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact allPstate_agree ha (usePStateReads (fun _ h => h))
  | exact agree_b64 ha .ZCR_EL1 (by decide)
  | exact agree_b64 ha .ZCR_EL2 (by decide)
  | exact agree_b64 ha .ZCR_EL3 (by decide)
  | exact agree_b64 ha .SMCR_EL1 (by decide)
  | exact agree_b64 ha .SMCR_EL2 (by decide)
  | exact agree_b64 ha .SMCR_EL3 (by decide)))

macro "length_step" : tactic => `(tactic| repeat'
  first
  | rl_heads lengthAgreementClosed resolving length_read
  | ev_known IsaWitness.Std.UserView.LengthAuto
  | rl_prims lengthAgreementClosed resolving length_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

private theorem requireLengthQuery (vl : Int) :
    LengthAgreement (__ArmCertRequireVectorLength vl) := by
  unfold _root_.ArmFull.Functions.__ArmCertRequireVectorLength
  length_step

theorem LengthAuto.ArmFull.Functions.__ArmCertRequireVectorLength (vl : Int) :
    LengthAgreement (__ArmCertRequireVectorLength vl) := requireLengthQuery vl

private theorem nonStreamingLengthQuery (u : Unit) :
    LengthAgreement (CurrentNSVL_read u) := by
  unfold _root_.ArmFull.Functions.CurrentNSVL_read
  length_step

theorem LengthAuto.ArmFull.Functions.CurrentNSVL_read (u : Unit) :
    LengthAgreement (CurrentNSVL_read u) := nonStreamingLengthQuery u

private theorem streamingLengthQuery (u : Unit) :
    LengthAgreement (CurrentSVL_read u) := by
  unfold _root_.ArmFull.Functions.CurrentSVL_read
  length_step

theorem LengthAuto.ArmFull.Functions.CurrentSVL_read (u : Unit) :
    LengthAgreement (CurrentSVL_read u) := streamingLengthQuery u

private theorem lengthQuery (u : Unit) : LengthAgreement (CurrentVL_read u) := by
  unfold ArmFull.Functions.CurrentVL_read
  length_step

/-- The complete result of the vector-length query agrees in every view that includes its reads. -/
theorem currentVl_agreement {V : List Loc} (mem : ∀ l ∈ lengthReads, l ∈ V) :
    ActionAgreement V SameNonRegs (CurrentVL_read ()) :=
  actionRequires_run (lengthQuery ()) mem

/-- Agreement through the full streaming-length query, including its assertions and draws. -/
theorem currentSvl_agreement {V : List Loc} (mem : ∀ l ∈ lengthReads, l ∈ V) :
    ActionAgreement V SameNonRegs (CurrentSVL_read ()) :=
  actionRequires_run (streamingLengthQuery ()) mem

theorem maxSvlLoc_in_lengthReads : Loc.bInt .«__max_implemented_smeveclen» ∈ lengthReads :=
  List.mem_append_left _ (List.mem_append_right _ (by decide))

end

end IsaWitness.Std.UserView
