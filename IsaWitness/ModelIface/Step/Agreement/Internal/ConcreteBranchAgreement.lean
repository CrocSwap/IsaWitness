/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

/-! Agreement for branch queries, the statistical-profiling path, and transaction-failure branches.
    -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Regime SimdAccess

@[expose] public section

@[expose] def branchReads : List Loc :=
  regimeReads ++ Mem.CallFootprintCore.allPStateLocs ++
    [.bBitVec_64 .BRBFCR_EL1, .bBitVec_64 .MDCR_EL3, .bBitVec_64 .BRBCR_EL1,
     .bBitVec_64 .BRBCR_EL2, .bBitVec_64 .TCR_EL1, .bBitVec_64 .TCR_EL2, .bBitVec_64 .TCR_EL3,
     .bBitVec_64 .MDCR_EL2, .bBitVec_64 .PMBLIMITR_EL1, .bBitVec_64 .PMBSR_EL1,
     .bBitVec_64 .PMSCR_EL1, .bBitVec_64 .PMSCR_EL2,
     .bBitVec_64 .SPESamplePreviousBranchAddress,
     .bBool .SPESamplePreviousBranchAddressValid,
     .bVector_BitVec_64_32 .SPESampleAddress,
     .bVector_Bool_32 .SPESampleAddressValid,
     .bBitVec_8 .SPESampleSubclass,
     .bBitVec_64 .SPESampleEvents,
     .bBitVec_64 .PMSIDR_EL1,
     .bBool .SPESampleInFlight]

def BranchActionAgreement {α : Type} (p : SailM α) : Prop := ActionRequires branchReads p

theorem branchAgreementClosed : ClosedRL (Agree branchReads) @BranchActionAgreement :=
  actionRequires_closed branchReads

private theorem useBranchRegimeReads {V : List Loc} (h : ∀ l ∈ branchReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_left _ m))

private theorem useBranchPStateReads {V : List Loc} (h : ∀ l ∈ branchReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_right _ m))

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
  | exact allPstate_agree ha (useBranchPStateReads (fun _ h => h))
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
  | ev_known_i IsaWitness.Std.UserView.BranchAuto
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
  branch_query_step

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
  branch_query_step

theorem BranchAuto.ArmFull.Functions.S1TranslationRegime (el : BitVec 2) :
    BranchActionAgreement (S1TranslationRegime el) := by
  unfold _root_.ArmFull.Functions.S1TranslationRegime
  branch_query_step

theorem BranchAuto.ArmFull.Functions.HavePACExt (u : Unit) : BranchActionAgreement (HavePACExt u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HavePACExt
  branch_query_step

theorem BranchAuto.ArmFull.Functions.EffectiveTBI (addr : BitVec 64) (instr : Bool) (el : BitVec 2)
    :
    BranchActionAgreement (EffectiveTBI addr instr el) := by
  unfold _root_.ArmFull.Functions.EffectiveTBI
  branch_query_step

theorem BranchAuto.ArmFull.Functions.AddrTop (addr : BitVec 64) (instr : Bool) (el : BitVec 2) :
    BranchActionAgreement (AddrTop addr instr el) := by
  unfold _root_.ArmFull.Functions.AddrTop
  branch_query_step

theorem branchAddressQuery (addr : BitVec 64) (el : BitVec 2) :
    BranchActionAgreement (AArch64_BranchAddr addr el) := by
  unfold AArch64_BranchAddr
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
    | ev_known_i IsaWitness.Std.UserView.BranchAuto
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
    | ev_known_i IsaWitness.Std.UserView.BranchAuto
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
  branch_query_step

private theorem agree_copy_whole {V : List Loc} {dst : Loc} {a b : Regs}
    (seed : Regs) (unique : ∀ l, overlap dst l = true → l = dst)
    (h : Agree V a b) : Agree V (dst.copy seed a) (dst.copy seed b) := by
  intro l hl
  cases he : overlap dst l with
  | true =>
    obtain rfl := unique l he
    rw [copy_src, copy_dst]
  | false =>
    have ha := Loc.copy_frame dst l he seed a l (by simp)
    have hb := Loc.copy_frame dst l he seed b l (by simp)
    exact agreeAt_trans (agreeAt_trans (agreeAt_symm ha) (h l hl)) hb

private theorem writeSingle {α : Type} {V : List Loc} (dst : Loc) (r : RegisterRef Regs α)
    (value : α) (unique : ∀ l, overlap dst l = true → l = dst)
    (copy : ∀ a b, dst.copy (r.set value a) b = r.set value b) :
    ActionAgreement V SameNonRegs (writeReg r value : SailM PUnit) := by
  intro s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have agree := agree_copy_whole (r.set value s.regs) unique ha
  simpa only [copy] using agree

private theorem scopedWriteSingle {α : Type} (dst : Loc) (r : RegisterRef Regs α)
    (value : α) (unique : ∀ l, overlap dst l = true → l = dst)
    (copy : ∀ a b, dst.copy (r.set value a) b = r.set value b) :
    BranchActionAgreement (writeReg r value : SailM PUnit) := by
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V _
  exact writeSingle dst r value unique copy

private theorem writeSPESamplePreviousBranchAddressQuery (v : BitVec 64) :
    BranchActionAgreement (writeReg Register.SPESamplePreviousBranchAddress v : SailM Unit) :=
  scopedWriteSingle (.bBitVec_64 .SPESamplePreviousBranchAddress)
      Register.SPESamplePreviousBranchAddress v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem writeSPESamplePreviousBranchAddressValidQuery (v : Bool) :
    BranchActionAgreement (writeReg Register.SPESamplePreviousBranchAddressValid v : SailM Unit) :=
  scopedWriteSingle (.bBool .SPESamplePreviousBranchAddressValid)
      Register.SPESamplePreviousBranchAddressValid v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem writeSPESampleAddressQuery (v : Vector (BitVec 64) 32) :
    BranchActionAgreement (writeReg Register.SPESampleAddress v : SailM Unit) :=
  scopedWriteSingle (.bVector_BitVec_64_32 .SPESampleAddress) Register.SPESampleAddress v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem writeSPESampleAddressValidQuery (v : Vector Bool 32) :
    BranchActionAgreement (writeReg Register.SPESampleAddressValid v : SailM Unit) :=
  scopedWriteSingle (.bVector_Bool_32 .SPESampleAddressValid) Register.SPESampleAddressValid v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem writeSPESampleSubclassQuery (v : BitVec 8) :
    BranchActionAgreement (writeReg Register.SPESampleSubclass v : SailM Unit) :=
  scopedWriteSingle (.bBitVec_8 .SPESampleSubclass) Register.SPESampleSubclass v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem writeSPESampleEventsQuery (v : BitVec 64) :
    BranchActionAgreement (writeReg Register.SPESampleEvents v : SailM Unit) :=
  scopedWriteSingle (.bBitVec_64 .SPESampleEvents) Register.SPESampleEvents v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem writeSPESampleClassQuery (v : BitVec 2) :
    BranchActionAgreement (writeReg Register.SPESampleClass v : SailM Unit) :=
  scopedWriteSingle (.bBitVec_2 .SPESampleClass) Register.SPESampleClass v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem writeSPESampleOpTypeQuery (v : OpType) :
    BranchActionAgreement (writeReg Register.SPESampleOpType v : SailM Unit) :=
  scopedWriteSingle (.field .SPESampleOpType) Register.SPESampleOpType v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem writeBranchtypetakenQuery (v : BranchType) :
    BranchActionAgreement (writeReg Register.Branchtypetaken v : SailM Unit) :=
  scopedWriteSingle (.field .Branchtypetaken) Register.Branchtypetaken v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem write__BranchTakenQuery (v : Bool) :
    BranchActionAgreement (writeReg Register.__BranchTaken v : SailM Unit) :=
  scopedWriteSingle (.field .__BranchTaken) Register.__BranchTaken v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem write_PCQuery (v : BitVec 64) :
    BranchActionAgreement (writeReg Register._PC v : SailM Unit) :=
  scopedWriteSingle (.field ._PC) Register._PC v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

theorem BranchAuto.ArmFull.Functions.StatisticalProfilingEnabled (u : Unit) :
    BranchActionAgreement (StatisticalProfilingEnabled u) := statisticalProfilingQuery u

private theorem impDefSpeBranchQuery (k : String)
    (h : ∀ s : State, ImpDefBool k s = .ok false s) :
    BranchActionAgreement (__IMPDEF_boolean k) := by
  show ActionRequires branchReads _
  unfold ActionRequires
  intro V _ s t ha hm
  change ResRel V SameNonRegs (ImpDefBool k s) (ImpDefBool k t)
  rw [h s, h t]
  exact ⟨rfl, ha, hm⟩

private theorem spePrevEretQuery : BranchActionAgreement (__IMPDEF_boolean "SPE prev br on eret") :=
  by
  apply impDefSpeBranchQuery
  intro s
  unfold ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]
  rfl

private theorem spePrevExceptionQuery : BranchActionAgreement
    (__IMPDEF_boolean "SPE prev br on exception") :=
  by
  apply impDefSpeBranchQuery
  intro s
  unfold ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]
  rfl

private theorem spePrevIsbQuery : BranchActionAgreement (__IMPDEF_boolean "SPE prev br on isb") :=
  by
  apply impDefSpeBranchQuery
  intro s
  unfold ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]
  rfl

macro "spe_write" : tactic => `(tactic| first
  | exact writeSPESamplePreviousBranchAddressQuery _
  | exact writeSPESamplePreviousBranchAddressValidQuery _
  | exact writeSPESampleAddressQuery _
  | exact writeSPESampleAddressValidQuery _
  | exact writeSPESampleSubclassQuery _
  | exact writeSPESampleEventsQuery _
  | exact writeSPESampleClassQuery _
  | exact writeSPESampleOpTypeQuery _
  | exact writeBranchtypetakenQuery _
  | exact write__BranchTakenQuery _
  | exact write_PCQuery _)

macro "spe_step" : tactic => `(tactic| repeat'
  first
  | rl_heads branchAgreementClosed resolving branch_query_read
  | ev_known_i IsaWitness.Std.UserView.BranchAuto
  | (ev_head __IMPDEF_boolean;
      first | exact spePrevEretQuery | exact spePrevExceptionQuery | exact spePrevIsbQuery)
  | (ev_head ArmFull.writeReg; spe_write)
  | (ev_head PreSail.writeReg; spe_write)
  | rl_prims branchAgreementClosed resolving branch_query_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem speBranchQuery {n : Nat} (target : BitVec n) (bt : BranchType)
    (conditional taken isIsb : Bool) :
    BranchActionAgreement (SPEBranch__1 target bt conditional taken isIsb) := by
  unfold SPEBranch__1
  spe_step

theorem BranchAuto.ArmFull.Functions.SPEBranch {n : Nat} (target : BitVec n) (bt : BranchType)
    (conditional taken : Bool) : BranchActionAgreement (SPEBranch target bt conditional taken) :=
  speBranchQuery target bt conditional taken false

theorem BranchAuto.ArmFull.Functions.HaveBRBExt (u : Unit) : BranchActionAgreement (HaveBRBExt u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveBRBExt
  branch_query_step

theorem BranchAuto.ArmFull.Functions.Hint_Branch (bt : BranchType) : BranchActionAgreement
    (Hint_Branch bt) :=
  writeBranchtypetakenQuery bt

theorem BranchAuto.ArmFull.Functions.AArch64_BranchAddr (addr : BitVec 64) (el : BitVec 2) :
    BranchActionAgreement (AArch64_BranchAddr addr el) := branchAddressQuery addr el


def recordsBranch (bt : BranchType) : Bool :=
  (bt == .BranchType_DIR) || ((bt == .BranchType_INDIR) ||
    ((bt == .BranchType_DIRCALL) || ((bt == .BranchType_INDCALL) || (bt == .BranchType_RET))))

private theorem nonRecordingBranchQuery (target : BitVec 64) (bt : BranchType)
    (skipBRBE : recordsBranch bt = false) :
    BranchActionAgreement (BranchTo target bt false) := by
  unfold BranchTo
  have noBrbe (x : Bool) : (x && recordsBranch bt) = false := by simp [skipBRBE]
  unfold recordsBranch at noBrbe
  have brbeNoop : (do let _ ← HaveBRBExt (); pure false : SailM Bool) = pure false := by
    funext s
    simp only [HaveBRBExt, bind, EStateM.bind, feature_run, pure_apply]
  simp only [noBrbe, brbeNoop, pure_bind, Bool.false_eq_true, ite_false]
  refine branchAgreementClosed.bind _ _
    (BranchAuto.ArmFull.Functions.Hint_Branch bt) (fun _ => ?_)
  spe_step

/-- The model's actual branch-record enable query on any view that includes its reads. -/
theorem branchRecordAllowed_agreement {V : List Loc} (mem : ∀ l ∈ branchReads, l ∈ V)
    (el : BitVec 2) :
    ActionAgreement V SameNonRegs (BranchRecordAllowed el) :=
  actionRequires_run (branchRecordAllowedQuery el) mem

/-- Transaction branch agreement including its complete statistical-profiling path. -/
theorem transactionBranch_agreement {V : List Loc} (mem : ∀ l ∈ branchReads, l ∈ V)
    (target : BitVec 64) :
    ActionAgreement V SameNonRegs (BranchTo target .BranchType_TMFAIL false) :=
  actionRequires_run (nonRecordingBranchQuery target .BranchType_TMFAIL (by decide)) mem

theorem exceptionBranch_agreement {V : List Loc} (mem : ∀ l ∈ branchReads, l ∈ V)
    (target : BitVec 64) :
    ActionAgreement V SameNonRegs (BranchTo target .BranchType_EXCEPTION false) :=
  actionRequires_run (nonRecordingBranchQuery target .BranchType_EXCEPTION (by decide)) mem

theorem eretBranch_agreement {V : List Loc} (mem : ∀ l ∈ branchReads, l ∈ V) (target : BitVec 64) :
    ActionAgreement V SameNonRegs (BranchTo target .BranchType_ERET false) :=
  actionRequires_run (nonRecordingBranchQuery target .BranchType_ERET (by decide)) mem

end

end IsaWitness.Std.UserView
