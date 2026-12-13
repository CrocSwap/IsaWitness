/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAccessAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionVectorAgreement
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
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
public import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionDebugAgreementDefs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionDebugAgreement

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
  fun l m => h l (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m))))

private theorem useEnablePStateReads {V : List Loc} (h : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V :=
  fun l m => h l (List.mem_append_left _
                  (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ m))))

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
  | exact agree_b64 ha .MDCR_EL3 (by decide)
  | exact agree_b64 ha .TCR_EL1 (by decide)
  | exact agree_b64 ha .TCR_EL2 (by decide)
  | exact agree_b64 ha .TCR_EL3 (by decide)
  | exact agree_b64 ha .VBAR_EL1 (by decide)
  | exact agree_b64 ha .VBAR_EL2 (by decide)
  | exact agree_b64 ha .VBAR_EL3 (by decide)
  | exact agree_b64 ha .SPSR_EL1 (by decide)
  | exact agree_b64 ha .SPSR_EL2 (by decide)
  | exact agree_b64 ha .SPSR_EL3 (by decide)
  | exact agree_b64 ha .HPFAR_EL2 (by decide)
  | exact (@congrArg Regs _ ((Loc.field .«__ThisInstrEnc»).copy a b) b
      Register.__ThisInstrEnc.get (ha _ (by decide)))
  | exact agree_b64 ha .MDCCSR_EL0 (by decide)
  | exact agree_b64 ha .DBGPRCR_EL1 (by decide)
  | exact agree_b64 ha .OSDLR_EL1 (by decide)
  | exact agree_b64 ha .OSECCR_EL1 (by decide)
  | exact agree_b64 ha .DLR_EL0 (by decide)
  | exact agree_b64 ha .DSPSR_EL0 (by decide)
  | exact agree_b64 ha .SCTLR_EL1 (by decide)
  | exact agree_b64 ha .SCTLR_EL2 (by decide)
  | exact agree_b64 ha .SCTLR_EL3 (by decide)
  | exact agree_b64 ha .GCSCR_EL1 (by decide)
  | exact agree_b64 ha .GCSCR_EL2 (by decide)
  | exact agree_b64 ha .GCSCR_EL3 (by decide)
  | exact agree_b32 ha ._EDSCR (by decide)
  | exact agree_b32 ha ._DBGPRCR (by decide)
  | exact agree_b32 ha ._DBGOSDLR (by decide)
  | exact agree_b32 ha ._EDECCR (by decide)
  | exact (@congrArg Regs Signal ((Loc.bSignal .DBGEN).copy a b) b Register.DBGEN.get
           (ha _ (by decide)))
  | exact (@congrArg Regs Signal ((Loc.bSignal .SPIDEN).copy a b) b Register.SPIDEN.get
           (ha _ (by decide)))
  | exact (@congrArg Regs Signal ((Loc.bSignal .RTPIDEN).copy a b) b Register.RTPIDEN.get
           (ha _ (by decide)))
  | exact (@congrArg Regs Signal ((Loc.bSignal .RLPIDEN).copy a b) b Register.RLPIDEN.get
           (ha _ (by decide)))
  | exact agree_b32 ha .EDESR (by decide)
  | exact (@congrArg Regs TMState ((Loc.field .TSTATE).copy a b) b Regs.TSTATE (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.field .«_PC»).copy a b) b Register._PC.get
           (ha _ (by decide)))))

macro "enable_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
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

theorem EnableAuto.ArmFull.Functions.IsSecureEL2Enabled (u : Unit) :
    EnableAgreement (IsSecureEL2Enabled u) := by
  cases u
  unfold _root_.ArmFull.Functions.IsSecureEL2Enabled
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

private theorem entryWriteBank64 (bank : Bank_BitVec_64) (value : BitVec 64) :
    EnableAgreement (writeReg (Regs.ref_BitVec_64 bank) value : SailM Unit) :=
  scopedWriteSingle (.bBitVec_64 bank) (Regs.ref_BitVec_64 bank) value
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => by simp [Loc.copy, Regs.ref_BitVec_64])

private theorem entryWriteBank32 (bank : Bank_BitVec_32) (value : BitVec 32) :
    EnableAgreement (writeReg (Regs.ref_BitVec_32 bank) value : SailM Unit) :=
  scopedWriteSingle (.bBitVec_32 bank) (Regs.ref_BitVec_32 bank) value
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => by simp [Loc.copy, Regs.ref_BitVec_32])

private theorem entryWriteBType (v : BitVec 2) :
    EnableAgreement (writeReg Register.BTypeNext v : SailM Unit) :=
  scopedWriteSingle (.field .BTypeNext) Register.BTypeNext v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem entryWritePstate (p : ProcState) :
    EnableAgreement (writeReg Register.PSTATE p : SailM Unit) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V _ s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  intro l hl
  have c := congrArg (fun r : Regs => { r with PSTATE := p }) (ha l hl)
  cases l <;> try (first | exact c | rfl)
  case pstate f => cases f <;> rfl
  case field f => cases f <;> exact c

macro "debug_write" : tactic => `(tactic| first
  | exact entryWritePstate _
  | exact entryWriteBType _
  | exact entryWriteBank64 _ _
  | exact entryWriteBank32 _ _)

macro "entry_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
  | (ev_head ArmFull.writeReg; debug_write)
  | (ev_head PreSail.writeReg; debug_write)
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem EnableAuto.ArmFull.Functions.VBAR_read (el : BitVec 2) :
    EnableAgreement (VBAR_read el) := by
  unfold _root_.ArmFull.Functions.VBAR_read
  entry_step

theorem vbarCurrentQuery (u : Unit) : EnableAgreement (VBAR_read__1 u) := by
  cases u
  unfold VBAR_read__1
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveFeatNMI (u : Unit) : EnableAgreement (HaveFeatNMI u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveFeatNMI
  entry_step

theorem psrQuery (target : ExceptionalOccurrenceTargetState) (n : Nat) :
    EnableAgreement (GetPSRFromPSTATE target n) := by
  unfold GetPSRFromPSTATE
  entry_step

private theorem badWidthSPSR (k : Unit → SailM Unit) :
    (ArmFull.assert false "sail-inputs/03-v8_base.sail:9816.22-9816.23" >>= k) =
    (throw (.Assertion "sail-inputs/03-v8_base.sail:9816.22-9816.23") : SailM Unit) := rfl

theorem spsrWriteQuery (value : BitVec 64) : EnableAgreement (SPSR_set (N := 64) value) := by
  unfold SPSR_set
  simp only [show (64 == 32) = false by decide, badWidthSPSR]
  entry_step

theorem EnableAuto.ArmFull.Functions.ELR_set (el : BitVec 2) (value : BitVec 64) :
    EnableAgreement (ELR_set el value) := by
  unfold _root_.ArmFull.Functions.ELR_set
  entry_step

theorem elrWriteQuery (value : BitVec 64) : EnableAgreement (ELR_set__1 value) := by
  unfold ELR_set__1
  entry_step

theorem EnableAuto.ArmFull.Functions.CurrentInstrSet (u : Unit) : EnableAgreement
    (CurrentInstrSet u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.CurrentInstrSet
  entry_step

theorem EnableAuto.ArmFull.Functions.AArch64_ExceptionClass (e : Exception) (el : BitVec 2) :
    EnableAgreement (AArch64_ExceptionClass e el) := by
  unfold _root_.ArmFull.Functions.AArch64_ExceptionClass
  entry_step

theorem EnableAuto.ArmFull.Functions.ESR_set (el : BitVec 2) (value : BitVec 64) :
    EnableAgreement (ESR_set el value) := by
  unfold _root_.ArmFull.Functions.ESR_set
  entry_step

theorem EnableAuto.ArmFull.Functions.FAR_set (el : BitVec 2) (value : BitVec 64) :
    EnableAgreement (FAR_set el value) := by
  unfold _root_.ArmFull.Functions.FAR_set
  entry_step

theorem EnableAuto.ArmFull.Functions.PFAR_set (el : BitVec 2) (value : BitVec 64) :
    EnableAgreement (PFAR_set el value) := by
  unfold _root_.ArmFull.Functions.PFAR_set
  entry_step

theorem reportExceptionQuery (e : ExceptionRecord) (el : BitVec 2) :
    EnableAgreement (AArch64_ReportException e el) := by
  unfold AArch64_ReportException
  entry_step

theorem EnableAuto.ArmFull.Functions.EDSCR_read (u : Unit) : EnableAgreement (EDSCR_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.EDSCR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.Halted (u : Unit) : EnableAgreement (Halted u) := by
  cases u
  unfold _root_.ArmFull.Functions.Halted
  entry_step

theorem EnableAuto.ArmFull.Functions.DBGPRCR_read (u : Unit) : EnableAgreement (DBGPRCR_read u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.DBGPRCR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.DBGOSDLR_read (u : Unit) : EnableAgreement (DBGOSDLR_read u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.DBGOSDLR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.DoubleLockStatus (u : Unit) : EnableAgreement
    (DoubleLockStatus u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.DoubleLockStatus
  entry_step

theorem EnableAuto.ArmFull.Functions.ExternalInvasiveDebugEnabled (u : Unit) : EnableAgreement
    (ExternalInvasiveDebugEnabled u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ExternalInvasiveDebugEnabled
  entry_step

theorem EnableAuto.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled (u : Unit) : EnableAgreement
    (ExternalSecureInvasiveDebugEnabled u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ExternalSecureInvasiveDebugEnabled
  entry_step

theorem EnableAuto.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled (u : Unit) : EnableAgreement
    (ExternalRealmInvasiveDebugEnabled u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ExternalRealmInvasiveDebugEnabled
  entry_step

theorem EnableAuto.ArmFull.Functions.ExternalRootInvasiveDebugEnabled (u : Unit) : EnableAgreement
    (ExternalRootInvasiveDebugEnabled u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ExternalRootInvasiveDebugEnabled
  entry_step

theorem EnableAuto.ArmFull.Functions.HaltingAllowed (u : Unit) : EnableAgreement (HaltingAllowed u)
    :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaltingAllowed
  entry_step

theorem EnableAuto.ArmFull.Functions.EDECCR_read (u : Unit) : EnableAgreement (EDECCR_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.EDECCR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.SCR_GEN_read (u : Unit) : EnableAgreement (SCR_GEN_read u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.SCR_GEN_read
  entry_step

theorem EnableAuto.ArmFull.Functions.GetCurrentEXLOCKEN (u : Unit) : EnableAgreement
    (GetCurrentEXLOCKEN u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.GetCurrentEXLOCKEN
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveIESB (u : Unit) : EnableAgreement (HaveIESB u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveIESB
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveDoubleFaultExt (u : Unit) : EnableAgreement
    (HaveDoubleFaultExt u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveDoubleFaultExt
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveTME (u : Unit) : EnableAgreement (HaveTME u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveTME
  entry_step

theorem EnableAuto.ArmFull.Functions.HaveExtendedECDebugEvents (u : Unit) : EnableAgreement
    (HaveExtendedECDebugEvents u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.HaveExtendedECDebugEvents
  entry_step

theorem EnableAuto.ArmFull.Functions.EndOfInstruction (u : Unit) : EnableAgreement
    (EndOfInstruction u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.EndOfInstruction
  entry_step

theorem EnableAuto.ArmFull.Functions.EDSCR_write (data : BitVec 32) : EnableAgreement
    (EDSCR_write data) :=
  by
  unfold _root_.ArmFull.Functions.EDSCR_write
  entry_step

theorem EnableAuto.ArmFull.Functions.DLR_write (data : BitVec 32) : EnableAgreement (DLR_write data)
    :=
  by
  unfold _root_.ArmFull.Functions.DLR_write
  entry_step

theorem EnableAuto.ArmFull.Functions.DSPSR_write (data : BitVec 32) : EnableAgreement
    (DSPSR_write data) :=
  by
  unfold _root_.ArmFull.Functions.DSPSR_write
  entry_step

theorem EnableAuto.ArmFull.Functions.DSPSR2_write (data : BitVec 32) : EnableAgreement
    (DSPSR2_write data) :=
  by
  unfold _root_.ArmFull.Functions.DSPSR2_write
  entry_step

theorem EnableAuto.ArmFull.Functions.SCTLR_read (el : BitVec 2) : EnableAgreement (SCTLR_read el) :=
  by
  unfold _root_.ArmFull.Functions.SCTLR_read
  entry_step

theorem EnableAuto.ArmFull.Functions.SCTLR_read__1 (u : Unit) : EnableAgreement (SCTLR_read__1 u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.SCTLR_read__1
  entry_step

theorem EnableAuto.ArmFull.Functions.UpdateEDSCRFields (u : Unit) :
    EnableAgreement (UpdateEDSCRFields u) := by
  cases u
  unfold _root_.ArmFull.Functions.UpdateEDSCRFields
  entry_step

theorem EnableAuto.ArmFull.Functions.ThisInstrAddr (n : Nat) : EnableAgreement (ThisInstrAddr n) :=
  by
  unfold _root_.ArmFull.Functions.ThisInstrAddr
  entry_step

theorem EnableAuto.ArmFull.Functions.GetPSRFromPSTATE (target : ExceptionalOccurrenceTargetState)
    (n : Nat) :
    EnableAgreement (GetPSRFromPSTATE target n) := psrQuery target n

theorem EnableAuto.ArmFull.Functions.SPSR_set (v : BitVec 64) : EnableAgreement (SPSR_set v) :=
  spsrWriteQuery v

theorem EnableAuto.ArmFull.Functions.ELR_set__1 (v : BitVec 64) : EnableAgreement (ELR_set__1 v) :=
  elrWriteQuery v

theorem EnableAuto.ArmFull.Functions.AArch64_ReportException (e : ExceptionRecord) (el : BitVec 2) :
    EnableAgreement (AArch64_ReportException e el) := reportExceptionQuery e el

theorem haltQuery
    (tx : EnableAgreement (FailTransaction .TMFailure_DBG false))
    (reason : BitVec 6) (async : Bool) : EnableAgreement (Halt__1 reason async) := by
  unfold Halt__1
  repeat'
    first
    | (ev_head FailTransaction; exact tx)
    | rl_heads enableAgreementClosed resolving enable_read
    | ev_known IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
    | (ev_head ArmFull.writeReg; debug_write)
    | (ev_head PreSail.writeReg; debug_write)
    | rl_prims enableAgreementClosed resolving enable_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem checkExceptionCatchQuery (onEntry : Bool)
    (halt : EnableAgreement (Halt DebugHalt_ExceptionCatch)) :
    EnableAgreement (CheckExceptionCatch onEntry) := by
  unfold CheckExceptionCatch
  repeat'
    first
    | (ev_head Halt; exact halt)
    | rl_heads enableAgreementClosed resolving enable_read
    | ev_known IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
    | (ev_head ArmFull.writeReg; debug_write)
    | (ev_head PreSail.writeReg; debug_write)
    | rl_prims enableAgreementClosed resolving enable_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

theorem debugEntryQuery (el : BitVec 2) (e : ExceptionRecord)
    (txn : ∀ cause, EnableAgreement (FailTransaction cause false))
    (gpr : EnableAgreement (AArch64_MaybeZeroRegisterUppers ()))
    (reset : EnableAgreement (ResetSVEState ()))
    (sve : ∀ el, EnableAgreement (MaybeZeroSVEUppers el)) :
    EnableAgreement (AArch64_TakeExceptionInDebugState el e) := by
  unfold AArch64_TakeExceptionInDebugState
  repeat'
    first
    | (ev_head FailTransaction; exact txn _)
    | (ev_head AArch64_MaybeZeroRegisterUppers; exact gpr)
    | (ev_head ResetSVEState; exact reset)
    | (ev_head MaybeZeroSVEUppers; exact sve _)
    | rl_heads enableAgreementClosed resolving enable_read
    | (ev_head SPSR_set; exact spsrWriteQuery _)
    | ev_known IsaWitness.Std.UserView.ExceptionDebugAgreement.EnableAuto
    | (ev_head ArmFull.writeReg; debug_write)
    | (ev_head PreSail.writeReg; debug_write)
    | rl_prims enableAgreementClosed resolving enable_read
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])

private theorem promote {α : Type} {p : SailM α} {V : List Loc}
    (hp : EnableAgreement p) (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs p :=
  actionRequires_run hp mem

private theorem fullTxn (cause : TMFailure) : EnableAgreement (FailTransaction cause false) := by
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact IsaWitness.Std.UserView.failTransactionFull_agreement
    (fun l h => mem l (List.mem_append_left _ (List.mem_append_right _ h))) cause false false _

theorem coversRegime {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ IsaWitness.Std.UserView.regimeReads, l ∈ V := useEnableRegimeReads mem

theorem coversPstate {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ Mem.CallFootprintCore.allPStateLocs, l ∈ V := useEnablePStateReads mem

theorem coversTxn {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ IsaWitness.Std.UserView.failTransactionReads, l ∈ V :=
  fun l h => mem l (List.mem_append_left _ (List.mem_append_right _ h))

theorem coversVectors {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    ∀ l ∈ IsaWitness.Std.UserView.ExceptionVectorAgreement.vectorReads, l ∈ V :=
  fun l h => mem l (List.mem_append_right _ h)

theorem txnFailure {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (cause : TMFailure) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (FailTransaction cause false) :=
  promote (fullTxn cause) mem

theorem usingA32 {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (UsingAArch32 ())
        :=
  promote (EnableAuto.ArmFull.Functions.UsingAArch32 ()) mem

theorem catchEntry {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (CheckExceptionCatch true) :=
  promote (checkExceptionCatchQuery true
           (haltQuery (fullTxn .TMFailure_DBG) DebugHalt_ExceptionCatch false)) mem

theorem debugEntry {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2)
    (e : ExceptionRecord) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_TakeExceptionInDebugState el e) :=
      by
  have gpr : EnableAgreement (AArch64_MaybeZeroRegisterUppers ()) := by
    show ActionRequires enableReads _
    unfold ActionRequires
    intro v sub
    exact IsaWitness.Std.UserView.ExceptionVectorAgreement.gprUpper
      (fun l h => sub l (List.mem_append_right _ h)) (usingA32 sub)
  have reset : EnableAgreement (ResetSVEState ()) := by
    show ActionRequires enableReads _
    unfold ActionRequires
    intro v sub
    exact IsaWitness.Std.UserView.ExceptionVectorAgreement.reset
        (fun l h => sub l (List.mem_append_right _ h))
  have sve (el : BitVec 2) : EnableAgreement (MaybeZeroSVEUppers el) := by
    show ActionRequires enableReads _
    unfold ActionRequires
    intro v sub
    exact IsaWitness.Std.UserView.ExceptionVectorAgreement.sveUpper
        (fun l h => sub l (List.mem_append_right _ h)) el
  exact promote (debugEntryQuery el e fullTxn gpr reset sve) mem

theorem halted {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (Halted ()) :=
  promote (EnableAuto.ArmFull.Functions.Halted ()) mem

theorem sctlr {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (SCTLR_read el) :=
  promote (EnableAuto.ArmFull.Functions.SCTLR_read el) mem

theorem sctlrCurrent {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (SCTLR_read__1 ())
        :=
  promote (EnableAuto.ArmFull.Functions.SCTLR_read__1 ()) mem

theorem savedPsr {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
      (GetPSRFromPSTATE .AArch64_NonDebugState 64) := promote (psrQuery _ 64) mem

theorem report {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (e : ExceptionRecord)
    (el : BitVec 2) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_ReportException e el) :=
  promote (reportExceptionQuery e el) mem

theorem vbar {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (VBAR_read el) :=
  promote (EnableAuto.ArmFull.Functions.VBAR_read el) mem

theorem vbarCurrent {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (VBAR_read__1 ())
        :=
  promote (vbarCurrentQuery ()) mem

theorem exlock {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (GetCurrentEXLOCKEN ()) :=
  promote (EnableAuto.ArmFull.Functions.GetCurrentEXLOCKEN ()) mem

theorem spsr {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (value : BitVec 64) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (SPSR_set value)
        :=
  promote (spsrWriteQuery value) mem

theorem elr {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (value : BitVec 64) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs (ELR_set__1 value)
        :=
  promote (elrWriteQuery value) mem

theorem haltExecution {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V)
    (reason : BitVec 6) (async : Bool) :
    ActionAgreement V SameNonRegs (Halt__1 reason async) :=
  promote (haltQuery (fullTxn .TMFailure_DBG) reason async) mem

end
end IsaWitness.Std.UserView.ExceptionDebugAgreement
