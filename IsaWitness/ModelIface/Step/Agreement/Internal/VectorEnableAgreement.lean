/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-! Agreement for FP and scalable-vector enable checks, including their security-state queries. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 900000

open Regime SimdAccess

public section

@[expose] def enableReads : List Loc :=
  regimeReads ++ Mem.CallFootprintCore.allPStateLocs ++
    [.bBitVec_64 .CPACR_EL1, .bBitVec_64 .CPTR_EL2, .bBitVec_64 .CPTR_EL3,
     .bBitVec_32 .NSACR, .bBitVec_32 ._CPACR, .bBitVec_32 ._HCPTR]

def EnableAgreement {α : Type} (p : SailM α) : Prop := ActionRequires enableReads p

private theorem enableAgreementClosed : ClosedRL (Agree enableReads) @EnableAgreement :=
  actionRequires_closed enableReads

private theorem useEnableRegimeReads {V : List Loc} (h : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_left _ m))

private theorem useEnablePStateReads {V : List Loc} (h : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_right _ m))

theorem EnableAuto.ArmFull.Functions.IsInHost (u : Unit) : EnableAgreement (IsInHost u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useEnableRegimeReads mem)

theorem EnableAuto.ArmFull.Functions.EL2Enabled (u : Unit) : EnableAgreement (EL2Enabled u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useEnableRegimeReads mem)

theorem EnableAuto.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) : EnableAgreement
    (ELUsingAArch32 el) :=
  by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useEnableRegimeReads mem) el

theorem EnableAuto.ArmFull.Functions.HaveEL (el : BitVec 2) : EnableAgreement (HaveEL el) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useEnableRegimeReads mem) el

theorem EnableAuto.ArmFull.Functions.HaveVirtHostExt (u : Unit) : EnableAgreement
    (HaveVirtHostExt u) :=
  by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_VHE

theorem EnableAuto.ArmFull.Functions.HaveSME (u : Unit) : EnableAgreement (HaveSME u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_SME

theorem EnableAuto.ArmFull.Functions.HaveSVE (u : Unit) : EnableAgreement (HaveSVE u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_SVE

macro "enable_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact allPstate_agree ha (useEnablePStateReads (fun _ h => h))
  | exact agree_b64 ha .CPACR_EL1 (by decide)
  | exact agree_b64 ha .CPTR_EL2 (by decide)
  | exact agree_b64 ha .CPTR_EL3 (by decide)
  | exact agree_b64 ha .HCR_EL2 (by decide)
  | exact agree_b64 ha .SCR_EL3 (by decide)
  | exact agree_b32 ha .SCR (by decide)
  | exact agree_b32 ha .NSACR (by decide)
  | exact agree_b32 ha ._CPACR (by decide)
  | exact agree_b32 ha ._HCPTR (by decide)))

macro "enable_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.EnableAuto
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

private theorem fp64EnabledQuery (el : BitVec 2) : EnableAgreement (AArch64_IsFPEnabled el) := by
  unfold AArch64_IsFPEnabled
  enable_step

private theorem originalSveEnabledQuery (el : BitVec 2) : EnableAgreement (IsOriginalSVEEnabled el)
    :=
  by
  unfold IsOriginalSVEEnabled
  enable_step

private theorem smeEnabledQuery (el : BitVec 2) : EnableAgreement (IsSMEEnabled el) := by
  unfold IsSMEEnabled
  enable_step

theorem EnableAuto.ArmFull.Functions.IsOriginalSVEEnabled (el : BitVec 2) :
    EnableAgreement (IsOriginalSVEEnabled el) := originalSveEnabledQuery el

theorem EnableAuto.ArmFull.Functions.IsSMEEnabled (el : BitVec 2) :
    EnableAgreement (IsSMEEnabled el) := smeEnabledQuery el

private theorem sveEnabledQuery (el : BitVec 2) : EnableAgreement (IsSVEEnabled el) := by
  unfold IsSVEEnabled
  enable_step

theorem EnableAuto.ArmFull.Functions.HaveRME (u : Unit) : EnableAgreement (HaveRME u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_RME

theorem EnableAuto.ArmFull.Functions.HaveSecureEL2Ext (u : Unit) :
    EnableAgreement (HaveSecureEL2Ext u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_SEL2

theorem EnableAuto.ArmFull.Functions.SecureOnlyImplementation (u : Unit) :
    EnableAgreement (SecureOnlyImplementation u) := by
  cases u
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V _ s t ha hm
  change ResRel V SameNonRegs (__IMPDEF_boolean "Secure-only implementation" s)
    (__IMPDEF_boolean "Secure-only implementation" t)
  unfold __IMPDEF_boolean
  rw [secureOnly_run, secureOnly_run]
  exact ⟨rfl, ha, hm⟩

theorem EnableAuto.ArmFull.Functions.HaveSecureState (u : Unit) :
    EnableAgreement (HaveSecureState u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveSecureState
  enable_step

theorem EnableAuto.ArmFull.Functions.EffectiveSCR_EL3_NS (u : Unit) :
    EnableAgreement (EffectiveSCR_EL3_NS u) := by
  cases u
  unfold _root_.ArmFull.Functions.EffectiveSCR_EL3_NS
  enable_step

theorem EnableAuto.ArmFull.Functions.Unreachable (u : Unit) :
    EnableAgreement (Unreachable u) := by
  cases u
  unfold _root_.ArmFull.Functions.Unreachable
  enable_step

theorem EnableAuto.ArmFull.Functions.SecurityStateAtEL (el : BitVec 2) :
    EnableAgreement (SecurityStateAtEL el) := by
  unfold _root_.ArmFull.Functions.SecurityStateAtEL
  enable_step

theorem EnableAuto.ArmFull.Functions.CurrentSecurityState (u : Unit) :
    EnableAgreement (CurrentSecurityState u) := by
  cases u
  unfold _root_.ArmFull.Functions.CurrentSecurityState
  enable_step

theorem EnableAuto.ArmFull.Functions.CPACR_read__1 (u : Unit) :
    EnableAgreement (CPACR_read__1 u) := by
  cases u
  unfold _root_.ArmFull.Functions.CPACR_read__1
  enable_step

theorem EnableAuto.ArmFull.Functions.HCPTR_read (u : Unit) :
    EnableAgreement (HCPTR_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.HCPTR_read
  enable_step

theorem EnableAuto.ArmFull.Functions.ConstrainUnpredictableBool (k : Unpredictable) :
    EnableAgreement (ConstrainUnpredictableBool k) := by
  unfold _root_.ArmFull.Functions.ConstrainUnpredictableBool
  enable_step

theorem EnableAuto.ArmFull.Functions.AArch64_IsFPEnabled (el : BitVec 2) :
    EnableAgreement (AArch64_IsFPEnabled el) := fp64EnabledQuery el

theorem EnableAuto.ArmFull.Functions.AArch32_IsFPEnabled (el : BitVec 2) :
    EnableAgreement (AArch32_IsFPEnabled el) := by
  unfold _root_.ArmFull.Functions.AArch32_IsFPEnabled
  enable_step

private theorem fpEnabledQuery (el : BitVec 2) : EnableAgreement (IsFPEnabled el) := by
  unfold IsFPEnabled
  enable_step

theorem fpEnabled_agreement {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2) :
    ActionAgreement V SameNonRegs (IsFPEnabled el) :=
  actionRequires_run (fpEnabledQuery el) mem

theorem sveEnabled_agreement {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2) :
    ActionAgreement V SameNonRegs (IsSVEEnabled el) :=
  actionRequires_run (sveEnabledQuery el) mem

theorem currentSecurity_agreement {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ActionAgreement V SameNonRegs (CurrentSecurityState ()) :=
  actionRequires_run (EnableAuto.ArmFull.Functions.CurrentSecurityState ()) mem

end

end IsaWitness.Std.UserView
