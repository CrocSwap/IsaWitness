/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.EvKnownI
public import IsaWitness.ModelIface.Step.Agreement.Internal.RegimeAgreement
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
public import IsaWitness.ModelIface.Step.ExceptionSErrorAgreementDefs
import IsaWitness.ModelIface.Step.ExceptionSErrorAgreementDefs
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionSErrorAgreement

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

macro "enable_read" : tactic => `(tactic| (
  intro a b ha
  first
  | exact allPstate_agree ha (useEnablePStateReads (fun _ h => h))
  | exact agree_b64 ha .HCR_EL2 (by decide)
  | exact agree_b64 ha .SCR_EL3 (by decide)
  | exact agree_b32 ha .SCR (by decide)
  | exact agree_b64 ha .SCTLR_EL1 (by decide)
  | exact agree_b64 ha .SCTLR_EL2 (by decide)
  | exact agree_b64 ha .SCTLR_EL3 (by decide)
  | exact agree_b32 ha ._EDSCR (by decide)
  | exact agree_b64 ha .MDCCSR_EL0 (by decide)
  | exact agree_b32 ha ._HCR (by decide)
  | exact (@congrArg Regs (Option InterruptID) ((Loc.bOption_InterruptID .__GIC_Pending).copy a b)
      b Register.__GIC_Pending.get (ha _ (by decide)))))

macro "enable_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionSErrorAgreement.EnableAuto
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

open IsaWitness.Std.Kit.Core.ObservationFrame

theorem EnableAuto.ArmFull.Functions.EDSCR_read (u : Unit) : EnableAgreement (EDSCR_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.EDSCR_read
  enable_step

theorem EnableAuto.ArmFull.Functions.Halted (u : Unit) : EnableAgreement (Halted u) := by
  cases u
  unfold _root_.ArmFull.Functions.Halted
  enable_step

theorem EnableAuto.ArmFull.Functions.EffectiveEA (u : Unit) : EnableAgreement (EffectiveEA u) := by
  cases u
  unfold _root_.ArmFull.Functions.EffectiveEA
  enable_step

theorem EnableAuto.ArmFull.Functions.HCR_read (u : Unit) : EnableAgreement (HCR_read u) := by
  cases u
  unfold _root_.ArmFull.Functions.HCR_read
  enable_step

theorem EnableAuto.ArmFull.Functions.SCTLR_read (el : BitVec 2) : EnableAgreement (SCTLR_read el) :=
  by
  unfold _root_.ArmFull.Functions.SCTLR_read
  enable_step

theorem EnableAuto.ArmFull.Functions.S1TranslationRegime__1 (u : Unit) :
    EnableAgreement (S1TranslationRegime__1 u) := by
  cases u
  unfold _root_.ArmFull.Functions.S1TranslationRegime__1
  enable_step

theorem EnableAuto.ArmFull.Functions.SCTLR_read__1 (u : Unit) : EnableAgreement (SCTLR_read__1 u) :=
  by
  cases u
  unfold _root_.ArmFull.Functions.SCTLR_read__1
  enable_step

theorem EnableAuto.ArmFull.Functions.HaveFeatNMI (u : Unit) : EnableAgreement (HaveFeatNMI u) := by
  cases u
  unfold _root_.ArmFull.Functions.HaveFeatNMI
  enable_step

theorem EnableAuto.ArmFull.Functions.__GIC_InterruptPending (u : Unit) :
    EnableAgreement (__GIC_InterruptPending u) := by
  cases u
  unfold _root_.ArmFull.Functions.__GIC_InterruptPending
  enable_step

theorem EnableAuto.ArmFull.Functions.IRQPending (u : Unit) : EnableAgreement (IRQPending u) := by
  cases u
  unfold _root_.ArmFull.Functions.IRQPending
  enable_step

theorem EnableAuto.ArmFull.Functions.AArch64_PendingUnmaskedPhysicalInterrupts (mask : BitVec 3) :
    EnableAgreement (AArch64_PendingUnmaskedPhysicalInterrupts mask) := by
  unfold _root_.ArmFull.Functions.AArch64_PendingUnmaskedPhysicalInterrupts
  enable_step

theorem EnableAuto.ArmFull.Functions.AArch32_PendingUnmaskedPhysicalInterrupts (u : Unit) :
    EnableAgreement (AArch32_PendingUnmaskedPhysicalInterrupts u) := by
  cases u
  unfold _root_.ArmFull.Functions.AArch32_PendingUnmaskedPhysicalInterrupts
  enable_step

private theorem noPendingSErrorBit (irq fiq : Bool) (mask : BitVec 3) :
    ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access
      ((0#1 ++ (if irq then 1#1 else 0#1) ++ (if fiq then 1#1 else 0#1)) &&& ~~~mask) 2])) == 1#1)
      = false := by
  revert irq fiq mask
  decide

private def ResultSatisfies {α : Type} (P : α → Prop) (p : SailM α) : Prop :=
  ∀ s t r, p s = .ok r t → P r

private theorem resultBind {α β : Type} {P : β → Prop} {p : SailM α} {k : α → SailM β}
    (h : ∀ a, ResultSatisfies P (k a)) : ResultSatisfies P (p >>= k) := by
  intro s t r hr
  cases hp : p s with
  | ok a u => exact h a u t r (by simpa only [Bind.bind, EStateM.bind, hp] using hr)
  | error err u =>
    simp only [Bind.bind, EStateM.bind, hp] at hr
    cases hr

private theorem resultIf {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : ResultSatisfies P a) (hb : ResultSatisfies P b) :
    ResultSatisfies P (if c then a else b) := by
  split <;> assumption

private theorem resultPure {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ResultSatisfies P (pure a) := by
  intro s t r hr
  change EStateM.Result.ok a s = .ok r t at hr
  cases hr
  exact ha

private def NoSError (r : Bool × Bool × Bool) : Prop := r.1 = false

macro "pending_result_step" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | ev_casesOn
  | ev_cases
  | (ev_head Bind.bind; refine resultBind (fun _ => ?_))
  | (ev_head ite; apply resultIf)
  | (ev_head Pure.pure; apply resultPure; exact noPendingSErrorBit _ _ _))

private theorem pending64Result (mask : BitVec 3) :
    ResultSatisfies NoSError (AArch64_PendingUnmaskedPhysicalInterrupts mask) := by
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  repeat' pending_result_step

private theorem pending32Result :
    ResultSatisfies NoSError (AArch32_PendingUnmaskedPhysicalInterrupts ()) := by
  unfold AArch32_PendingUnmaskedPhysicalInterrupts
  repeat'
    first
    | pending_result_step
    | (ev_head AArch64_PendingUnmaskedPhysicalInterrupts; exact pending64Result _)

private theorem pending32NoSError (s t : State) (r : Bool × Bool × Bool)
    (h : AArch32_PendingUnmaskedPhysicalInterrupts () s = .ok r t) : r.1 = false :=
  pending32Result s t r h

private theorem pending64NoSError (mask : BitVec 3) (s t : State) (r : Bool × Bool × Bool)
    (h : AArch64_PendingUnmaskedPhysicalInterrupts mask s = .ok r t) : r.1 = false :=
  pending64Result mask s t r h

private theorem suppressAbsentSError (iesb : Bool) (p : SailM (Bool × Bool × Bool))
    (absent : ∀ s t r, p s = .ok r t → r.1 = false) :
    (p >>= fun (a, _, _) => if a then ThrowSError iesb else pure ()) =
      (p >>= fun _ => pure ()) := by
  funext s
  cases h : p s with
  | error e t => simp only [Bind.bind, EStateM.bind, h]
  | ok r t =>
    have hr := absent s t r h
    rcases r with ⟨a, irq, fiq⟩
    have ha : a = false := hr
    subst a
    simp only [Bind.bind, EStateM.bind, h, Bool.false_eq_true, ite_false]

private theorem physicalSErrorExact (iesb : Bool) :
    TakeUnmaskedPhysicalSErrorInterrupts iesb =
      (do
        if ← UsingAArch32 () then
          let _ ← AArch32_PendingUnmaskedPhysicalInterrupts ()
          pure ()
        else
          let a ← readReg Register.PSTATE
          let i ← readReg Register.PSTATE
          let f ← readReg Register.PSTATE
          let _ ← AArch64_PendingUnmaskedPhysicalInterrupts (a.A +++ (i.I +++ f.F))
          pure () : SailM Unit) := by
  unfold TakeUnmaskedPhysicalSErrorInterrupts
  simp only [suppressAbsentSError iesb _ pending32NoSError,
    fun mask => suppressAbsentSError iesb _ (pending64NoSError mask)]

theorem physicalSErrorQuery (iesb : Bool) :
    EnableAgreement (TakeUnmaskedPhysicalSErrorInterrupts iesb) := by
  rw [physicalSErrorExact]
  enable_step

private theorem promote {α : Type} {p : SailM α} {V : List Loc}
    (hp : EnableAgreement p) (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs p :=
  actionRequires_run hp mem

theorem serror {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) (req : Bool) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
      (TakeUnmaskedPhysicalSErrorInterrupts req) := promote (physicalSErrorQuery req) mem

end
end IsaWitness.Std.UserView.ExceptionSErrorAgreement
