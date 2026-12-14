/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionEntryAgreement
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
public import IsaWitness.ModelIface.Step.ExceptionAdapterAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionAdapterAgreementDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionAdapterAgreement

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
  | exact agree_b64 ha .MDCR_EL3 (by decide)
  | exact agree_b64 ha .MDCR_EL2 (by decide)
  | exact agree_b64 ha .MDSCR_EL1 (by decide)
  | exact agree_b64 ha .HFGITR_EL2 (by decide)
  | exact agree_b32 ha .__ThisInstr (by decide)
  | exact agree_b32 ha ._HDCR (by decide)
  | exact agree_b32 ha ._HCR (by decide)
  | exact (@congrArg Regs (BitVec 4) ((Loc.bBitVec_4 .__currentCond).copy a b) b
      Register.__currentCond.get (ha _ (by decide)))
  | exact (@congrArg Regs _ ((Loc.field .«__ThisInstrEnc»).copy a b) b
      Register.__ThisInstrEnc.get (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.field .«_PC»).copy a b) b
      Register._PC.get (ha _ (by decide)))))

macro "enable_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionAdapterAgreement.EnableAuto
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

private theorem writeAdapterPstate (p : ProcState) :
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

private theorem fixedTrapCondition :
    __IMPDEF_boolean "Condition valid for trapped T32" = (pure false : SailM Bool) := by
  funext s
  unfold __IMPDEF_boolean ImpDefBool
  simp (config := {decide := true}) only [↓reduceIte]

macro "adaptor_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionAdapterAgreement.EnableAuto
  | (ev_head ArmFull.writeReg; exact writeAdapterPstate _)
  | (ev_head PreSail.writeReg; exact writeAdapterPstate _)
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem EnableAuto.ArmFull.Functions.ThisInstr (u : Unit) : EnableAgreement (ThisInstr u) := by
  cases u
  unfold _root_.ArmFull.Functions.ThisInstr
  adaptor_step

theorem EnableAuto.ArmFull.Functions.ThisInstrAddr (n : Nat) : EnableAgreement (ThisInstrAddr n) :=
  by
  unfold _root_.ArmFull.Functions.ThisInstrAddr
  adaptor_step

theorem EnableAuto.ArmFull.Functions.ThisInstrLength (u : Unit) : EnableAgreement
    (ThisInstrLength u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ThisInstrLength
  adaptor_step

theorem EnableAuto.ArmFull.Functions.NextInstrAddr (n : Nat) : EnableAgreement (NextInstrAddr n) :=
  by
  unfold _root_.ArmFull.Functions.NextInstrAddr
  adaptor_step

theorem EnableAuto.ArmFull.Functions.ConditionHolds (cond : BitVec 4) : EnableAgreement
    (ConditionHolds cond) :=
  by
  unfold _root_.ArmFull.Functions.ConditionHolds
  adaptor_step

theorem EnableAuto.ArmFull.Functions.AArch32_CurrentCond (u : Unit) : EnableAgreement
    (AArch32_CurrentCond u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.AArch32_CurrentCond
  adaptor_step

theorem EnableAuto.ArmFull.Functions.ConditionSyndrome (u : Unit) : EnableAgreement
    (ConditionSyndrome u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.ConditionSyndrome
  simp only [fixedTrapCondition, pure_bind, Bool.false_eq_true, ite_false]
  adaptor_step

theorem EnableAuto.ArmFull.Functions.ExceptionSyndrome (e : Exception) : EnableAgreement
    (ExceptionSyndrome e) :=
  by
  unfold _root_.ArmFull.Functions.ExceptionSyndrome
  adaptor_step

theorem EnableAuto.ArmFull.Functions.AArch64_SystemAccessTrapSyndrome (instr : BitVec 32) (ec : Int)
    :
    EnableAgreement (AArch64_SystemAccessTrapSyndrome instr ec) := by
  unfold _root_.ArmFull.Functions.AArch64_SystemAccessTrapSyndrome
  adaptor_step

theorem EnableAuto.ArmFull.Functions.AArch32_ITAdvance (u : Unit) : EnableAgreement
    (AArch32_ITAdvance u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.AArch32_ITAdvance
  adaptor_step

theorem EnableAuto.ArmFull.Functions.DebugTargetFrom (s : SecurityState) : EnableAgreement
    (DebugTargetFrom s) :=
  by
  unfold _root_.ArmFull.Functions.DebugTargetFrom
  adaptor_step

theorem EnableAuto.ArmFull.Functions.DebugTarget (u : Unit) : EnableAgreement (DebugTarget u) := by
  cases u
  unfold _root_.ArmFull.Functions.DebugTarget
  adaptor_step

theorem EnableAuto.ArmFull.Functions.SSAdvance (u : Unit) : EnableAgreement (SSAdvance u) := by
  cases u
  unfold _root_.ArmFull.Functions.SSAdvance
  adaptor_step

macro "entry_adapter" a:term:max : tactic => `(tactic| repeat'
  first
  | (ev_head AArch64_TakeException; exact $a _ _ _ _)
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionAdapterAgreement.EnableAuto
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

theorem systemTrapQuery
    (entry : (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off))) (el : BitVec 2)
        (ec : Int) :
    EnableAgreement (AArch64_SystemAccessTrap el ec) := by
  unfold AArch64_SystemAccessTrap
  entry_adapter entry

theorem supervisorCallQuery
    (entry : (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off))) (imm : BitVec 16)
        :
    EnableAgreement (AArch64_CallSupervisor imm) := by
  unfold AArch64_CallSupervisor
  entry_adapter entry

theorem softwareBreakpointQuery
    (entry : (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off))) (imm : BitVec 16)
        :
    EnableAgreement (AArch64_SoftwareBreakpoint imm) := by
  unfold AArch64_SoftwareBreakpoint
  entry_adapter entry

theorem stackAlignmentFaultQuery
    (entry : (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off)))  :
    EnableAgreement (AArch64_SPAlignmentFault ()) := by
  unfold AArch64_SPAlignmentFault
  entry_adapter entry

theorem branchTargetFaultQuery
    (entry : (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off))) (va : BitVec 52)
        :
    EnableAgreement (AArch64_BranchTargetException va) := by
  unfold AArch64_BranchTargetException
  entry_adapter entry

theorem undefinedFaultQuery
    (entry : (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off)))  :
    EnableAgreement (AArch64_UndefinedFault ()) := by
  unfold AArch64_UndefinedFault
  entry_adapter entry

theorem fpAccessTrapQuery
    (entry : (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off))) (el : BitVec 2) :
    EnableAgreement (AArch64_AdvSIMDFPAccessTrap el) := by
  unfold AArch64_AdvSIMDFPAccessTrap
  entry_adapter entry

theorem supervisorTrapQuery
    (entry : (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off))) (imm : BitVec 16)
        :
    EnableAgreement (AArch64_CheckForSVCTrap imm) := by
  unfold AArch64_CheckForSVCTrap
  entry_adapter entry

private theorem promote {α : Type} {p : SailM α} {V : List Loc}
    (hp : EnableAgreement p) (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs p :=
  actionRequires_run hp mem

private theorem entryAgreement :
    (∀ el e pc off, EnableAgreement (AArch64_TakeException el e pc off)) :=
  by
  intro el e pc off
  show ActionRequires enableReads _
  unfold ActionRequires
  intro V mem
  exact IsaWitness.Std.UserView.ExceptionEntryAgreement.takeException_agreement
    (fun l h => mem l (List.mem_append_right _ h)) el e pc off

theorem systemTrap {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2) (ec : Int) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_SystemAccessTrap el ec) :=
  promote (systemTrapQuery entryAgreement el ec) mem


theorem supervisorCall {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (imm : BitVec 16) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_CallSupervisor imm) :=
  promote (supervisorCallQuery entryAgreement imm) mem


theorem softwareBreakpoint {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (imm : BitVec 16) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_SoftwareBreakpoint imm) :=
  promote (softwareBreakpointQuery entryAgreement imm) mem


theorem stackAlignmentFault {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V)  :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_SPAlignmentFault ()) :=
  promote (stackAlignmentFaultQuery entryAgreement ) mem


theorem branchTargetFault {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (va : BitVec 52) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_BranchTargetException va) :=
  promote (branchTargetFaultQuery entryAgreement va) mem


theorem undefinedFault {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V)  :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_UndefinedFault ()) :=
  promote (undefinedFaultQuery entryAgreement ) mem


theorem fpAccessTrap {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (el : BitVec 2) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_AdvSIMDFPAccessTrap el) :=
  promote (fpAccessTrapQuery entryAgreement el) mem


theorem supervisorTrap {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (imm : BitVec 16) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
        (AArch64_CheckForSVCTrap imm) :=
  promote (supervisorTrapQuery entryAgreement imm) mem


end
end IsaWitness.Std.UserView.ExceptionAdapterAgreement
