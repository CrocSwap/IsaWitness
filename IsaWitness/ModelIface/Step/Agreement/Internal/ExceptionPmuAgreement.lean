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
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Kit.EvKnownI

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ExceptionPmuAgreement

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Kit.Closure
    IsaWitness.Std.Kit.Closure.RL
open IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView (ResRel agree_mono')
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

public section

@[expose] def enableReads : List Loc :=
  regimeReads ++ Mem.CallFootprintCore.allPStateLocs ++
    [.bBool .SPESampleInFlight,
     .bBitVec_64 .SPESampleEvents,
     .bBitVec_64 .MDCR_EL2,
     .bBitVec_64 .PMCR_EL0,
     .bInt .NUM_PMU_COUNTERS,
     .field .PMUEventAccumulator,
     .bVector_BitVec_64_32 .PMEVTYPER_EL0,
     .bVector_BitVec_32_31 ._PMEVTYPER]

def EnableAgreement {α : Type} (p : SailM α) : Prop := ActionRequires enableReads p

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
  | exact (@congrArg Regs (Bool) ((Loc.bBool .SPESampleInFlight).copy a b) b
      Register.SPESampleInFlight.get (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .SPESampleEvents).copy a b) b
      Register.SPESampleEvents.get (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .MDCR_EL2).copy a b) b
      Register.MDCR_EL2.get (ha _ (by decide)))
  | exact (@congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .PMCR_EL0).copy a b) b
      Register.PMCR_EL0.get (ha _ (by decide)))
  | exact (@congrArg Regs (Int) ((Loc.bInt .NUM_PMU_COUNTERS).copy a b) b
      Register.NUM_PMU_COUNTERS.get (ha _ (by decide)))
  | exact (@congrArg Regs (Vector Int 31) ((Loc.field .PMUEventAccumulator).copy a b) b
      Register.PMUEventAccumulator.get (ha _ (by decide)))
  | exact (@congrArg Regs (Vector (BitVec 64) 32) ((Loc.bVector_BitVec_64_32 .PMEVTYPER_EL0).copy a
                                                   b) b
      Register.PMEVTYPER_EL0.get (ha _ (by decide)))
  | exact (@congrArg Regs (Vector (BitVec 32) 31) ((Loc.bVector_BitVec_32_31 ._PMEVTYPER).copy a
                                                   b) b
      Register._PMEVTYPER.get (ha _ (by decide)))))

macro "enable_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionPmuAgreement.EnableAuto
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


private theorem setAccumulatorQuery (v : Vector Int 31) :
    EnableAgreement (writeReg Register.PMUEventAccumulator v : SailM Unit) :=
  scopedWriteSingle (.field .PMUEventAccumulator) Register.PMUEventAccumulator v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem setSpeEventQuery (v : BitVec 64) :
    EnableAgreement (writeReg Register.SPESampleEvents v : SailM Unit) :=
  scopedWriteSingle (.bBitVec_64 .SPESampleEvents) Register.SPESampleEvents v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq])
    (fun _ _ => rfl)

private theorem getAccumulatorQuery :
    EnableAgreement (readReg Register.PMUEventAccumulator : SailM (Vector Int 31)) := by
  apply enableAgreementClosed.readReg Register.PMUEventAccumulator
  intro a b ha
  have loc := ha (.field .PMUEventAccumulator) (by decide)
  exact @congrArg Regs (Vector Int 31) ((Loc.field .PMUEventAccumulator).copy a b) b
    Regs.PMUEventAccumulator loc

macro "pmu_step" : tactic => `(tactic| repeat'
  first
  | rl_heads enableAgreementClosed resolving enable_read
  | ev_known_i IsaWitness.Std.UserView.ExceptionPmuAgreement.EnableAuto
  | exact getAccumulatorQuery
  | (ev_head ArmFull.writeReg; first | exact setAccumulatorQuery _ | exact setSpeEventQuery _)
  | (ev_head PreSail.writeReg; first | exact setAccumulatorQuery _ | exact setSpeEventQuery _)
  | rl_prims enableAgreementClosed resolving enable_read
  | ev_unfold_head
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

private theorem getCounterExact :
    GetNumEventCounters () = (readReg Register.NUM_PMU_COUNTERS : SailM Int) := by
  unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [↓reduceIte]

theorem EnableAuto.ArmFull.Functions.GetNumEventCounters (u : Unit) :
    EnableAgreement (GetNumEventCounters u) := by
  cases u
  rw [getCounterExact]
  pmu_step

theorem EnableAuto.ArmFull.Functions.PMEVTYPER_read (n : Nat) : EnableAgreement (PMEVTYPER_read n)
    :=
  by
  unfold _root_.ArmFull.Functions.PMEVTYPER_read
  pmu_step

theorem EnableAuto.ArmFull.Functions.PMUEvent__2 (event : BitVec 16) (incr i : Int) :
    EnableAgreement (PMUEvent__2 event incr i) := by
  unfold _root_.ArmFull.Functions.PMUEvent__2
  pmu_step

theorem EnableAuto.ArmFull.Functions.HavePMUv3ICNTR (u : Unit) :
    EnableAgreement (HavePMUv3ICNTR u) := by
  cases u
  unfold _root_.ArmFull.Functions.HavePMUv3ICNTR
  pmu_step

theorem EnableAuto.ArmFull.Functions.SPEEvent (event : BitVec 16) :
    EnableAgreement (SPEEvent event) := by
  unfold _root_.ArmFull.Functions.SPEEvent
  pmu_step


private def perfSample (event : BitVec 16) : SailM Unit := do
  if ← readReg Register.SPESampleInFlight then SPEEvent event else pure ()

private def eventCountersDisabled : SailM Bool := do
  let pmcr ← readReg Register.PMCR_EL0
  if _get_PMCR_EL0_Type_E pmcr == 0#1 then
    let mdcr ← readReg Register.MDCR_EL2
    pure (_get_MDCR_EL2_Type_HPME mdcr == 0#1)
  else pure false

private def eventCounters (event : BitVec 16) (incr : Int) : SailM Unit := do
  let counters ← GetNumEventCounters ()
  if counters != 0 then
    let mut u := ()
    for i in [0:counters - 1:1]i do
      let () := u
      u ← PMUEvent__2 event incr i
    pure u
  else pure ()

private theorem eventCounters_agreement (event : BitVec 16) (incr : Int) :
    EnableAgreement (eventCounters event incr) := by
  unfold eventCounters
  pmu_step

private theorem countersDisabled_agreement : EnableAgreement eventCountersDisabled := by
  unfold eventCountersDisabled
  pmu_step

private theorem perfSample_agreement (event : BitVec 16) : EnableAgreement (perfSample event) := by
  unfold perfSample
  pmu_step

private theorem pmuBindIf {α β : Type} {c : Prop} [Decidable c] (x y : SailM α) (k : α → SailM β) :
    ((if c then x else y) >>= k) = (if c then x >>= k else y >>= k) := by
  split <;> rfl

private theorem brbInstrDisabled :
    (do
      if ← HaveAArch64 () then
        let _ ← HavePMUv3ICNTR ()
        pure false
      else pure false : SailM Bool) = pure false := by
  funext st
  simp only [HavePMUv3ICNTR, haveAArch64_run, bind, EStateM.bind, pure_apply, feature_run,
             sail_ite_apply]
  cases haveAArch64 st.regs <;> rfl

private theorem pmuUnitSuffix (p : SailM Unit) : (p >>= fun _ => pure ()) = p := by
  have h : (fun _ : Unit => (pure () : SailM Unit)) = pure := by
    funext u
    cases u
    rfl
  rw [h, bind_pure]

set_option maxHeartbeats 450000 in
private theorem brbPmuSource :
    PMUEvent PMU_EVENT_BRB_FILTRATE =
      (do
        perfSample PMU_EVENT_BRB_FILTRATE
        let disabled ← eventCountersDisabled
        if disabled then pure () else eventCounters PMU_EVENT_BRB_FILTRATE 1 : SailM Unit) := by
  unfold PMUEvent PMUEvent__1 perfSample eventCountersDisabled eventCounters
  simp only [show (PMU_EVENT_BRB_FILTRATE == PMU_EVENT_INST_RETIRED) = false by decide,
    Bool.and_false, brbInstrDisabled, bind_assoc, pure_bind, bind_pure,
    Bool.false_eq_true, ite_false, pmuBindIf, pmuUnitSuffix]
  rfl

theorem brbPmuQuery : EnableAgreement (PMUEvent PMU_EVENT_BRB_FILTRATE) := by
  rw [brbPmuSource]
  exact enableAgreementClosed.bind _ _ (perfSample_agreement _) (fun _ =>
    enableAgreementClosed.bind _ _ countersDisabled_agreement (fun disabled =>
      iteG enableAgreementClosed _ _ _ (enableAgreementClosed.pure _)
        (eventCounters_agreement _ _)))

private theorem promote {α : Type} {p : SailM α} {V : List Loc}
    (hp : EnableAgreement p) (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs p :=
  actionRequires_run hp mem

theorem brbEvent {V : List Loc} (mem : ∀ l ∈ enableReads, l ∈ V) :
    IsaWitness.Std.UserView.ActionAgreement V IsaWitness.Std.UserView.SameNonRegs
      (PMUEvent PMU_EVENT_BRB_FILTRATE) := promote brbPmuQuery mem

end
end IsaWitness.Std.UserView.ExceptionPmuAgreement
