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
public import IsaWitness.ModelIface.Step.SpeQueryAgreementDefs
import IsaWitness.ModelIface.Step.SpeQueryAgreementDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-! `ActionRequires speReads` for `StatisticalProfilingEnabled` and its callees (lane M3): the
`FlagQuery` proofs over the smaller read set `speReads`. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView.SpeQuery

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

open Regime SimdAccess

@[expose] public section

theorem speAgreementClosed : ClosedRL (Agree speReads) @SpeActionAgreement :=
  actionRequires_closed speReads

private theorem useSpeRegimeReads {V : List Loc} (h : ∀ l ∈ speReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _ m)

private theorem pstateEL_bind {α : Type}
    (f : BitVec 2 → SailM α)
    (finish : ∀ el, ActionRequires speReads (f el)) :
    ActionRequires speReads (do let p ← readReg Register.PSTATE; f p.EL) := by
  unfold ActionRequires
  intro V mem
  exact readEl_agreement (mem _ (by decide)) f (fun el => actionRequires_run (finish el) mem)

private theorem pstateNRW_bind {α : Type}
    (f : BitVec 1 → SailM α)
    (finish : ∀ nrw, ActionRequires speReads (f nrw)) :
    ActionRequires speReads (do let p ← readReg Register.PSTATE; f p.nRW) := by
  unfold ActionRequires
  intro V mem a b agree related
  have mode := SimdAccess.agree_pstateField agree .nRW (mem _ (by decide))
  change a.regs.PSTATE.nRW = b.regs.PSTATE.nRW at mode
  change ResRel V SameNonRegs (f a.regs.PSTATE.nRW a) (f b.regs.PSTATE.nRW b)
  rw [mode]
  exact actionRequires_run (finish _) mem a b agree related

theorem SpeAuto.ArmFull.Functions.IsInHost (u : Unit) : SpeActionAgreement (IsInHost u) := by
  cases u
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact isInHost_agreement (useSpeRegimeReads mem)

theorem SpeAuto.ArmFull.Functions.EL2Enabled (u : Unit) : SpeActionAgreement (EL2Enabled u) :=
  by
  cases u
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact el2Enabled_agreement (useSpeRegimeReads mem)

theorem SpeAuto.ArmFull.Functions.ELUsingAArch32 (el : BitVec 2) : SpeActionAgreement
    (ELUsingAArch32 el) :=
  by
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact elUsingAny_agreement (useSpeRegimeReads mem) el

theorem SpeAuto.ArmFull.Functions.HaveEL (el : BitVec 2) : SpeActionAgreement (HaveEL el) :=
  by
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact haveEl_agreement (useSpeRegimeReads mem) el

theorem SpeAuto.ArmFull.Functions.HaveVirtHostExt (u : Unit) : SpeActionAgreement
    (HaveVirtHostExt u) :=
  by
  cases u
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_VHE

macro "spe_query_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact agree_b64 ha .HCR_EL2 (by decide)
  | exact agree_b64 ha .SCR_EL3 (by decide)
  | exact agree_b32 ha .SCR (by decide)
  | exact agree_b64 ha .MDCR_EL3 (by decide)
  | exact agree_b64 ha .MDCR_EL2 (by decide)
  | exact agree_b64 ha .PMBLIMITR_EL1 (by decide)
  | exact agree_b64 ha .PMBSR_EL1 (by decide)
  | exact agree_b64 ha .PMSCR_EL1 (by decide)
  | exact agree_b64 ha .PMSCR_EL2 (by decide)))

macro "spe_query_step" : tactic => `(tactic| repeat'
  first
  | rl_heads speAgreementClosed resolving spe_query_read
  | ev_known_i IsaWitness.Std.UserView.SpeQuery.SpeAuto
  | rl_prims speAgreementClosed resolving spe_query_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem SpeAuto.ArmFull.Functions.HaveRME (u : Unit) : SpeActionAgreement (HaveRME u) := by
  cases u
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_RME

theorem SpeAuto.ArmFull.Functions.HaveSecureEL2Ext (u : Unit) :
    SpeActionAgreement (HaveSecureEL2Ext u) := by
  cases u
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) .FEAT_SEL2

theorem SpeAuto.ArmFull.Functions.SecureOnlyImplementation (u : Unit) :
    SpeActionAgreement (SecureOnlyImplementation u) := by
  cases u
  show ActionRequires speReads _
  unfold ActionRequires
  intro V _ s t ha hm
  change ResRel V SameNonRegs (__IMPDEF_boolean "Secure-only implementation" s)
    (__IMPDEF_boolean "Secure-only implementation" t)
  unfold __IMPDEF_boolean
  rw [secureOnly_run, secureOnly_run]
  exact ⟨rfl, ha, hm⟩

theorem SpeAuto.ArmFull.Functions.HaveSecureState (u : Unit) :
    SpeActionAgreement (HaveSecureState u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveSecureState
  spe_query_step

theorem SpeAuto.ArmFull.Functions.EffectiveSCR_EL3_NS (u : Unit) :
    SpeActionAgreement (EffectiveSCR_EL3_NS u) := by
  cases u
  unfold _root_.ArmFull.Functions.EffectiveSCR_EL3_NS
  spe_query_step

theorem SpeAuto.ArmFull.Functions.Unreachable (u : Unit) :
    SpeActionAgreement (Unreachable u) := by
  cases u
  unfold _root_.ArmFull.Functions.Unreachable
  spe_query_step

theorem SpeAuto.ArmFull.Functions.SecurityStateAtEL (el : BitVec 2) :
    SpeActionAgreement (SecurityStateAtEL el) := by
  unfold _root_.ArmFull.Functions.SecurityStateAtEL
  spe_query_step

theorem SpeAuto.ArmFull.Functions.CurrentSecurityState (u : Unit) :
    SpeActionAgreement (CurrentSecurityState u) := by
  cases u
  unfold _root_.ArmFull.Functions.CurrentSecurityState
  exact pstateEL_bind _ (fun el => SpeAuto.ArmFull.Functions.SecurityStateAtEL el)

theorem SpeAuto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    SpeActionAgreement (IsFeatureImplemented f) := by
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem SpeAuto.ArmFull.Functions.ELIsInHost (el : BitVec 2) :
    SpeActionAgreement (ELIsInHost el) := by
  show ActionRequires speReads _
  unfold ActionRequires
  intro V mem
  exact hostMode_agreement (useSpeRegimeReads mem) el

theorem SpeAuto.ArmFull.Functions.HaveAArch32 (u : Unit) : SpeActionAgreement (HaveAArch32 u)
    :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch32
  spe_query_step

theorem SpeAuto.ArmFull.Functions.HaveAArch64 (u : Unit) : SpeActionAgreement (HaveAArch64 u)
    :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch64
  spe_query_step

theorem SpeAuto.ArmFull.Functions.UsingAArch32 (u : Unit) : SpeActionAgreement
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
  change ActionRequires speReads (do let p ← readReg Register.PSTATE; after p.nRW)
  apply pstateNRW_bind after
  intro nrw
  dsimp only [after]
  spe_query_step

theorem SpeAuto.ArmFull.Functions.HaveStatisticalProfiling (u : Unit) :
    SpeActionAgreement (HaveStatisticalProfiling u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveStatisticalProfiling
  spe_query_step

theorem SpeAuto.ArmFull.Functions.IsSecureEL2Enabled (u : Unit) :
    SpeActionAgreement (IsSecureEL2Enabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.IsSecureEL2Enabled
  spe_query_step

theorem SpeAuto.ArmFull.Functions.C27bSelect (allowed : BitVec 256) :
    SpeActionAgreement (C27bSelect allowed) := by
  unfold _root_.ArmFull.Functions.C27bSelect
  spe_query_step

theorem reservedSimpleAllowedQuery (i : Int) :
    SpeActionAgreement (C27bSimpleAllowed .Unpredictable_RESERVEDNSxB i) := by
  change SpeActionAgreement (if i != 4 then if i != 5 then
    (do pure ((← HaveSecureEL2Ext ()) || (i ≥b 2))) else pure false else pure false)
  spe_query_step

theorem reservedConstrainQuery (width : Nat) :
    SpeActionAgreement (ConstrainUnpredictableBits .Unpredictable_RESERVEDNSxB width) := by
  unfold ConstrainUnpredictableBits
  repeat'
    first
    | (ev_head C27bSimpleAllowed; exact reservedSimpleAllowedQuery _)
    | rl_heads speAgreementClosed resolving spe_query_read
    | ev_known_i IsaWitness.Std.UserView.SpeQuery.SpeAuto
    | rl_prims speAgreementClosed resolving spe_query_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem SpeAuto.ArmFull.Functions.ProfilingBufferOwner (u : Unit) :
    SpeActionAgreement (ProfilingBufferOwner u) := by
  cases u
  unfold _root_.ArmFull.Functions.ProfilingBufferOwner
  repeat'
    first
    | (ev_head ConstrainUnpredictableBits; exact reservedConstrainQuery _)
    | rl_heads speAgreementClosed resolving spe_query_read
    | ev_known_i IsaWitness.Std.UserView.SpeQuery.SpeAuto
    | rl_prims speAgreementClosed resolving spe_query_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem SpeAuto.ArmFull.Functions.ProfilingBufferEnabled (u : Unit) :
    SpeActionAgreement (ProfilingBufferEnabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.ProfilingBufferEnabled
  spe_query_step

theorem SpeAuto.ArmFull.Functions.StatisticalProfilingEnabled__1 (el : BitVec 2) :
    SpeActionAgreement (StatisticalProfilingEnabled__1 el) := by
  unfold _root_.ArmFull.Functions.StatisticalProfilingEnabled__1
  spe_query_step

theorem statisticalProfilingQuery (u : Unit) :
    SpeActionAgreement (StatisticalProfilingEnabled u) := by
  cases u
  unfold StatisticalProfilingEnabled
  exact pstateEL_bind _ (fun el => SpeAuto.ArmFull.Functions.StatisticalProfilingEnabled__1 el)

end
end IsaWitness.Std.UserView.SpeQuery
