/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionPmuAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Copy
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.LocFrame.Shared
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.ExceptionBrbeAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionBrbeAgreementDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionBrbeAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel agree_mono')
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

@[expose] public section

theorem enableAgreementClosed : ClosedRL (Agree enableReads) @EnableAgreement :=
  actionRequires_closed enableReads

private theorem useEnableRegimeReads {V : List Loc} (h : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ regimeReads, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))

private theorem useEnablePStateReads {V : List Loc} (h : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V :=
  fun l m => h l (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m)))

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

macro "enable_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact allPstate_agree ha (useEnablePStateReads (fun _ h => h))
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
  | exact (@congrArg Regs Int ((Loc.bInt .NUM_BRBE_RECORDS).copy a b) b
      Register.NUM_BRBE_RECORDS.get (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .BRBIDR0_EL1).copy a b) b
      Register.BRBIDR0_EL1.get (ha _ (by decide)))
  | exact (@congrArg Regs (Int) ((Loc.bInt .__cycle_count).copy a b) b
      Register.__cycle_count.get (ha _ (by decide)))
  | exact (@congrArg Regs (Int) ((Loc.bInt .__last_cycle_count).copy a b) b
      Register.__last_cycle_count.get (ha _ (by decide)))
  | exact (@congrArg Regs (Bool) ((Loc.bBool .__last_branch_valid).copy a b) b
      Register.__last_branch_valid.get (ha _ (by decide)))
  | exact (@congrArg Regs (TMState) ((Loc.field .TSTATE).copy a b) b
      Register.TSTATE.get (ha _ (by decide)))
  | exact (@congrArg Regs (Vector (BitVec 64) 64) ((Loc.bVector_BitVec_64_64 .Records_SRC).copy a
                                                   b) b
      Register.Records_SRC.get (ha _ (by decide)))
  | exact (@congrArg Regs (Vector (BitVec 64) 64) ((Loc.bVector_BitVec_64_64 .Records_TGT).copy a
                                                   b) b
      Register.Records_TGT.get (ha _ (by decide)))
  | exact (@congrArg Regs (Vector (BitVec 64) 64) ((Loc.bVector_BitVec_64_64 .Records_INF).copy a
                                                   b) b
      Register.Records_INF.get (ha _ (by decide)))))

macro "enable_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionBrbeAgreement.EnableAuto
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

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

theorem EnableAuto.ArmFull.Functions.ConstrainUnpredictableBool (k : Unpredictable) :
    EnableAgreement (ConstrainUnpredictableBool k) := by
  unfold _root_.ArmFull.Functions.ConstrainUnpredictableBool
  enable_step

theorem EnableAuto.ArmFull.Functions.IsFeatureImplemented (f : Feature) :
    EnableAgreement (IsFeatureImplemented f) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact feature_agreement (mem _ (by decide)) f

theorem EnableAuto.ArmFull.Functions.ELIsInHost (el : BitVec 2) :
    EnableAgreement (ELIsInHost el) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact hostMode_agreement (useEnableRegimeReads mem) el

theorem EnableAuto.ArmFull.Functions.HaveBRBEv1p1 (u : Unit) :
    EnableAgreement (HaveBRBEv1p1 u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveBRBEv1p1
  enable_step

theorem branchRecordAllowedQuery (el : BitVec 2) : EnableAgreement (BranchRecordAllowed el) := by
  unfold BranchRecordAllowed
  enable_step

theorem EnableAuto.ArmFull.Functions.HaveAArch32 (u : Unit) : EnableAgreement (HaveAArch32 u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch32
  enable_step

theorem EnableAuto.ArmFull.Functions.HaveAArch64 (u : Unit) : EnableAgreement (HaveAArch64 u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveAArch64
  enable_step

theorem EnableAuto.ArmFull.Functions.UsingAArch32 (u : Unit) : EnableAgreement (UsingAArch32 u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.UsingAArch32
  enable_step

theorem EnableAuto.ArmFull.Functions.S1TranslationRegime (el : BitVec 2) :
    EnableAgreement (S1TranslationRegime el) := by
  unfold _root_.ArmFull.Functions.S1TranslationRegime
  enable_step

theorem EnableAuto.ArmFull.Functions.HavePACExt (u : Unit) : EnableAgreement (HavePACExt u) := by
  cases u
  unfold _root_.ArmFull.Functions.HavePACExt
  enable_step

theorem EnableAuto.ArmFull.Functions.EffectiveTBI (addr : BitVec 64) (instr : Bool) (el : BitVec 2)
    :
    EnableAgreement (EffectiveTBI addr instr el) := by
  unfold _root_.ArmFull.Functions.EffectiveTBI
  enable_step

theorem EnableAuto.ArmFull.Functions.AddrTop (addr : BitVec 64) (instr : Bool) (el : BitVec 2) :
    EnableAgreement (AddrTop addr instr el) := by
  unfold _root_.ArmFull.Functions.AddrTop
  enable_step

theorem branchAddressQuery (addr : BitVec 64) (el : BitVec 2) :
    EnableAgreement (AArch64_BranchAddr addr el) := by
  unfold AArch64_BranchAddr
  enable_step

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
    EnableAgreement (writeReg r value : SailM PUnit) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V _
  exact writeSingle dst r value unique copy

private theorem set__last_cycle_countQuery (v : Int) :
    EnableAgreement (writeReg Register.__last_cycle_count v : SailM Unit) :=
  scopedWriteSingle (.bInt .__last_cycle_count) Register.__last_cycle_count v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem set__last_branch_validQuery (v : Bool) :
    EnableAgreement (writeReg Register.__last_branch_valid v : SailM Unit) :=
  scopedWriteSingle (.bBool .__last_branch_valid) Register.__last_branch_valid v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem setRecords_SRCQuery (v : Vector (BitVec 64) 64) :
    EnableAgreement (writeReg Register.Records_SRC v : SailM Unit) :=
  scopedWriteSingle (.bVector_BitVec_64_64 .Records_SRC) Register.Records_SRC v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem setRecords_TGTQuery (v : Vector (BitVec 64) 64) :
    EnableAgreement (writeReg Register.Records_TGT v : SailM Unit) :=
  scopedWriteSingle (.bVector_BitVec_64_64 .Records_TGT) Register.Records_TGT v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem setRecords_INFQuery (v : Vector (BitVec 64) 64) :
    EnableAgreement (writeReg Register.Records_INF v : SailM Unit) :=
  scopedWriteSingle (.bVector_BitVec_64_64 .Records_INF) Register.Records_INF v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem setBRBFCR_EL1Query (v : BitVec 64) :
    EnableAgreement (writeReg Register.BRBFCR_EL1 v : SailM Unit) :=
  scopedWriteSingle (.bBitVec_64 .BRBFCR_EL1) Register.BRBFCR_EL1 v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

macro "brbe_write" : tactic => `(tactic| first
  | exact set__last_cycle_countQuery _
  | exact set__last_branch_validQuery _
  | exact setRecords_SRCQuery _
  | exact setRecords_TGTQuery _
  | exact setRecords_INFQuery _
  | exact setBRBFCR_EL1Query _)

macro "brbe_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionBrbeAgreement.EnableAuto
  | (ev_head ArmFull.writeReg; brbe_write)
  | (ev_head PreSail.writeReg; brbe_write)
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem EnableAuto.ArmFull.Functions.BranchRawCycleCount (u : Unit) :
    EnableAgreement (BranchRawCycleCount u) := by
  cases u
  unfold _root_.ArmFull.Functions.BranchRawCycleCount
  brbe_step

theorem EnableAuto.ArmFull.Functions.BRBCycleCountingEnabled (u : Unit) :
    EnableAgreement (BRBCycleCountingEnabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.BRBCycleCountingEnabled
  brbe_step

theorem EnableAuto.ArmFull.Functions.FirstBranchAfterProhibited (u : Unit) :
    EnableAgreement (FirstBranchAfterProhibited u) := by
  cases u
  unfold _root_.ArmFull.Functions.FirstBranchAfterProhibited
  brbe_step

theorem EnableAuto.ArmFull.Functions.BranchEncCycleCount (u : Unit) :
    EnableAgreement (BranchEncCycleCount u) := by
  cases u
  unfold _root_.ArmFull.Functions.BranchEncCycleCount
  brbe_step

private theorem brbeNumImpDef :
    __IMPDEF_integer "Number of BRB records" = (readReg Register.NUM_BRBE_RECORDS : SailM Int) := by
  unfold __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [↓reduceIte]

theorem EnableAuto.ArmFull.Functions.GetBRBENumRecords (u : Unit) :
    EnableAgreement (GetBRBENumRecords u) := by
  cases u
  unfold _root_.ArmFull.Functions.GetBRBENumRecords
  simp only [brbeNumImpDef]
  brbe_step

theorem EnableAuto.ArmFull.Functions.UpdateBranchRecordBuffer (ccu : BitVec 1) (cc : BitVec 14)
    (failed tx : BitVec 1) (bt : BitVec 6) (el : BitVec 2) (mispredict : BitVec 1)
    (valid : BitVec 2) (src tgt : BitVec 64) :
    EnableAgreement (UpdateBranchRecordBuffer ccu cc failed tx bt el mispredict valid src tgt) := by
  unfold _root_.ArmFull.Functions.UpdateBranchRecordBuffer
  brbe_step

theorem EnableAuto.ArmFull.Functions.BranchRecordAllowed (el : BitVec 2) :
    EnableAgreement (BranchRecordAllowed el) := branchRecordAllowedQuery el

theorem EnableAuto.ArmFull.Functions.AArch64_BranchAddr (va : BitVec 64) (el : BitVec 2) :
    EnableAgreement (AArch64_BranchAddr va el) := branchAddressQuery va el

theorem EnableAuto.ArmFull.Functions.HaveTME (u : Unit) : EnableAgreement (HaveTME u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveTME
  brbe_step

theorem brbeException_agreement
    (pmu : EnableAgreement (PMUEvent PMU_EVENT_BRB_FILTRATE))
    (e : ExceptionRecord) (ret target : BitVec 64) (el : BitVec 2) (syscall : Bool) :
    EnableAgreement (BRBEException e ret target el syscall) := by
  unfold BRBEException
  repeat'
    first
    | (ev_head PMUEvent; exact pmu)
    | rl_heads enableAgreementClosed resolving enable_read
    | ev_known_i IsaWitness.Std.UserView.ExceptionBrbeAgreement.EnableAuto
    | (ev_head ArmFull.writeReg; brbe_write)
    | (ev_head PreSail.writeReg; brbe_write)
    | rl_prims enableAgreementClosed resolving enable_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

private theorem promote {α : Type} {p : SailM α} {V : List Loc}
    (hp : EnableAgreement p) (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs p :=
  actionRequires_run hp mem

theorem brbeEntry {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (e : ExceptionRecord)
    (ret target : BitVec 64) (el : BitVec 2) (syscall : Bool) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
      (BRBEException e ret target el syscall) := by
  have pmu : EnableAgreement (PMUEvent PMU_EVENT_BRB_FILTRATE) := by
    show ActionRequires enableReads _
    unfold ActionRequires
    intro view subset
    exact IsaWitness.Std.UserView.ExceptionPmuAgreement.brbEvent
        (fun l h => subset l (List.mem_append_right _ h))
  exact promote (brbeException_agreement pmu e ret target el syscall) mem

end
end IsaWitness.Std.UserView.ExceptionBrbeAgreement
