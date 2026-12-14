/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.FlagQueryAgreementDefs
import IsaWitness.ModelIface.Step.FlagQueryAgreementDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-! Read agreement for BRBE and SPE queries across NZCV writes. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView.FlagQuery

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

open Regime SimdAccess

@[expose] public section

theorem branchAgreementClosed : ClosedRL (Agree branchReads) @BranchActionAgreement :=
  actionRequires_closed branchReads

private theorem useBranchRegimeReads {V : List Loc} (h : ∀ l ∈ branchReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _ m)

private theorem pstateEL_bind {α : Type}
    (f : BitVec 2 → SailM α)
    (finish : ∀ el, ActionRequires branchReads (f el)) :
    ActionRequires branchReads (do let p ← readReg Register.PSTATE; f p.EL) := by
  unfold ActionRequires
  intro V mem
  exact readEl_agreement (mem _ (by decide)) f (fun el => actionRequires_run (finish el) mem)

private theorem pstateNRW_bind {α : Type}
    (f : BitVec 1 → SailM α)
    (finish : ∀ nrw, ActionRequires branchReads (f nrw)) :
    ActionRequires branchReads (do let p ← readReg Register.PSTATE; f p.nRW) := by
  unfold ActionRequires
  intro V mem a b agree related
  have mode := SimdAccess.agree_pstateField agree .nRW (mem _ (by decide))
  change a.regs.PSTATE.nRW = b.regs.PSTATE.nRW at mode
  change ResRel V SameNonRegs (f a.regs.PSTATE.nRW a) (f b.regs.PSTATE.nRW b)
  rw [mode]
  exact actionRequires_run (finish _) mem a b agree related

theorem BranchAuto.ArmFull.Functions.IsInHost (u : Unit) : BranchActionAgreement (IsInHost u) := by
  cases u
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useBranchRegimeReads mem)

theorem BranchAuto.ArmFull.Functions.EL2Enabled (u : Unit) : BranchActionAgreement (EL2Enabled u) :=
  by
  cases u
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useBranchRegimeReads mem)

theorem BranchAuto.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) : BranchActionAgreement
    (ELUsingAArch32 el) :=
  by
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useBranchRegimeReads mem) el

theorem BranchAuto.ArmFull.Functions.HaveEL (el : BitVec 2) : BranchActionAgreement (HaveEL el) :=
  by
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useBranchRegimeReads mem) el

theorem BranchAuto.ArmFull.Functions.HaveVirtHostExt (u : Unit) : BranchActionAgreement
    (HaveVirtHostExt u) :=
  by
  cases u
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_VHE

macro "branch_query_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact agree_b64 ha .HCR_EL2 (by decide)
  | exact agree_b64 ha .SCR_EL3 (by decide)
  | exact agree_b32 ha .SCR (by decide)
  | exact agree_b64 ha .BRBFCR_EL1 (by decide)
  | exact agree_b64 ha .MDCR_EL3 (by decide)
  | exact agree_b64 ha .BRBCR_EL1 (by decide)
  | exact agree_b64 ha .BRBCR_EL2 (by decide)
  | exact agree_b64 ha .TCR_EL1 (by decide)
  | exact agree_b64 ha .TCR_EL2 (by decide)
  | exact agree_b64 ha .TCR_EL3 (by decide)
  | exact agree_b64 ha .MDCR_EL2 (by decide)
  | exact agree_b64 ha .PMBLIMITR_EL1 (by decide)
  | exact agree_b64 ha .PMBSR_EL1 (by decide)
  | exact agree_b64 ha .PMSCR_EL1 (by decide)
  | exact agree_b64 ha .PMSCR_EL2 (by decide)
  | exact (@congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .SPESamplePreviousBranchAddress).copy a b)
      b Register.SPESamplePreviousBranchAddress.get (ha _ (by decide)))
  | exact (@congrArg Regs (Bool) ((Loc.bBool .SPESamplePreviousBranchAddressValid).copy a b)
      b Register.SPESamplePreviousBranchAddressValid.get (ha _ (by decide)))
  | exact (@congrArg Regs (Vector (BitVec 64) 32) ((Loc.bVector_BitVec_64_32
      .SPESampleAddress).copy a b)
      b Register.SPESampleAddress.get (ha _ (by decide)))
  | exact (@congrArg Regs (Vector Bool 32) ((Loc.bVector_Bool_32 .SPESampleAddressValid).copy a b)
      b Register.SPESampleAddressValid.get (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 8) ((Loc.bBitVec_8 .SPESampleSubclass).copy a b)
      b Register.SPESampleSubclass.get (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .SPESampleEvents).copy a b)
      b Register.SPESampleEvents.get (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .PMSIDR_EL1).copy a b)
      b Register.PMSIDR_EL1.get (ha _ (by decide)))
  | exact (@congrArg Regs (Bool) ((Loc.bBool .SPESampleInFlight).copy a b)
      b Register.SPESampleInFlight.get (ha _ (by decide)))))

macro "branch_query_step" : tactic => `(tactic| repeat'
  first
  | rl_heads branchAgreementClosed resolving branch_query_read
  | ev_known_i IsaWitness.Std.UserView.FlagQuery.BranchAuto
  | rl_prims branchAgreementClosed resolving branch_query_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem BranchAuto.ArmFull.Functions.HaveRME (u : Unit) : BranchActionAgreement (HaveRME u) := by
  cases u
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_RME

theorem BranchAuto.ArmFull.Functions.HaveSecureEL2Ext (u : Unit) :
    BranchActionAgreement (HaveSecureEL2Ext u) := by
  cases u
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_SEL2

theorem BranchAuto.ArmFull.Functions.SecureOnlyImplementation (u : Unit) :
    BranchActionAgreement (SecureOnlyImplementation u) := by
  cases u
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V _ s t ha hm
  change ResRel V SameNonRegs (__IMPDEF_boolean "Secure-only implementation" s)
    (__IMPDEF_boolean "Secure-only implementation" t)
  unfold __IMPDEF_boolean
  rw [secureOnly_run, secureOnly_run]
  exact ⟨rfl, ha, hm⟩

theorem BranchAuto.ArmFull.Functions.HaveSecureState (u : Unit) :
    BranchActionAgreement (HaveSecureState u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveSecureState
  branch_query_step

theorem BranchAuto.ArmFull.Functions.EffectiveSCR_EL3_NS (u : Unit) :
    BranchActionAgreement (EffectiveSCR_EL3_NS u) := by
  cases u
  unfold _root_.ArmFull.Functions.EffectiveSCR_EL3_NS
  branch_query_step

theorem BranchAuto.ArmFull.Functions.Unreachable (u : Unit) :
    BranchActionAgreement (Unreachable u) := by
  cases u
  unfold _root_.ArmFull.Functions.Unreachable
  branch_query_step

theorem BranchAuto.ArmFull.Functions.SecurityStateAtEL (el : BitVec 2) :
    BranchActionAgreement (SecurityStateAtEL el) := by
  unfold _root_.ArmFull.Functions.SecurityStateAtEL
  branch_query_step

theorem BranchAuto.ArmFull.Functions.CurrentSecurityState (u : Unit) :
    BranchActionAgreement (CurrentSecurityState u) := by
  cases u
  unfold _root_.ArmFull.Functions.CurrentSecurityState
  exact pstateEL_bind _ (fun el => BranchAuto.ArmFull.Functions.SecurityStateAtEL el)

theorem BranchAuto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    BranchActionAgreement (IsFeatureImplemented f) := by
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem BranchAuto.ArmFull.Functions.ELIsInHost (el : BitVec 2) :
    BranchActionAgreement (ELIsInHost el) := by
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V mem
  exact hostMode_agreement (useBranchRegimeReads mem) el

theorem BranchAuto.ArmFull.Functions.HaveBRBEv1p1 (u : Unit) :
    BranchActionAgreement (HaveBRBEv1p1 u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveBRBEv1p1
  branch_query_step

theorem branchRecordAllowedQuery (el : BitVec 2) : BranchActionAgreement (BranchRecordAllowed el) :=
  by
  unfold BranchRecordAllowed
  branch_query_step

theorem BranchAuto.ArmFull.Functions.HaveAArch32 (u : Unit) : BranchActionAgreement (HaveAArch32 u)
    :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch32
  branch_query_step

theorem BranchAuto.ArmFull.Functions.HaveAArch64 (u : Unit) : BranchActionAgreement (HaveAArch64 u)
    :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch64
  branch_query_step

theorem BranchAuto.ArmFull.Functions.UsingAArch32 (u : Unit) : BranchActionAgreement
    (UsingAArch32 u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.UsingAArch32
  let after (nrw : BitVec 1) : SailM Bool := do
    let aarch32 := nrw == 1#1
    let allowed32 ← _root_.ArmFull.Functions.HaveAArch32 ()
    if !allowed32 then
      ArmFull.assert (!aarch32) "sail-inputs/03-v8_base.sail:4029.32-4029.33"
    let allowed64 ← _root_.ArmFull.Functions.HaveAArch64 ()
    if !allowed64 then
      ArmFull.assert aarch32 "sail-inputs/03-v8_base.sail:4032.22-4032.23"
    pure aarch32
  change ActionRequires branchReads (do let p ← readReg Register.PSTATE; after p.nRW)
  apply pstateNRW_bind after
  intro nrw
  dsimp only [after]
  branch_query_step

theorem BranchAuto.ArmFull.Functions.HaveStatisticalProfiling (u : Unit) :
    BranchActionAgreement (HaveStatisticalProfiling u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveStatisticalProfiling
  branch_query_step

theorem BranchAuto.ArmFull.Functions.IsSecureEL2Enabled (u : Unit) :
    BranchActionAgreement (IsSecureEL2Enabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.IsSecureEL2Enabled
  branch_query_step

theorem BranchAuto.ArmFull.Functions.C27bSelect (allowed : BitVec 256) :
    BranchActionAgreement (C27bSelect allowed) := by
  unfold _root_.ArmFull.Functions.C27bSelect
  branch_query_step

theorem reservedSimpleAllowedQuery (i : Int) :
    BranchActionAgreement (C27bSimpleAllowed .Unpredictable_RESERVEDNSxB i) := by
  change BranchActionAgreement (if i != 4 then if i != 5 then
    (do pure ((← HaveSecureEL2Ext ()) || (i ≥b 2))) else pure false else pure false)
  branch_query_step

theorem reservedConstrainQuery (width : Nat) :
    BranchActionAgreement (ConstrainUnpredictableBits .Unpredictable_RESERVEDNSxB width) := by
  unfold ConstrainUnpredictableBits
  repeat'
    first
    | (ev_head C27bSimpleAllowed; exact reservedSimpleAllowedQuery _)
    | rl_heads branchAgreementClosed resolving branch_query_read
    | ev_known_i IsaWitness.Std.UserView.FlagQuery.BranchAuto
    | rl_prims branchAgreementClosed resolving branch_query_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem BranchAuto.ArmFull.Functions.ProfilingBufferOwner (u : Unit) :
    BranchActionAgreement (ProfilingBufferOwner u) := by
  cases u
  unfold _root_.ArmFull.Functions.ProfilingBufferOwner
  repeat'
    first
    | (ev_head ConstrainUnpredictableBits; exact reservedConstrainQuery _)
    | rl_heads branchAgreementClosed resolving branch_query_read
    | ev_known_i IsaWitness.Std.UserView.FlagQuery.BranchAuto
    | rl_prims branchAgreementClosed resolving branch_query_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem BranchAuto.ArmFull.Functions.ProfilingBufferEnabled (u : Unit) :
    BranchActionAgreement (ProfilingBufferEnabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.ProfilingBufferEnabled
  branch_query_step

theorem BranchAuto.ArmFull.Functions.StatisticalProfilingEnabled__1 (el : BitVec 2) :
    BranchActionAgreement (StatisticalProfilingEnabled__1 el) := by
  unfold _root_.ArmFull.Functions.StatisticalProfilingEnabled__1
  branch_query_step

theorem statisticalProfilingQuery (u : Unit) :
    BranchActionAgreement (StatisticalProfilingEnabled u) := by
  cases u
  unfold StatisticalProfilingEnabled
  exact pstateEL_bind _ (fun el => BranchAuto.ArmFull.Functions.StatisticalProfilingEnabled__1 el)

end
end IsaWitness.Std.UserView.FlagQuery
