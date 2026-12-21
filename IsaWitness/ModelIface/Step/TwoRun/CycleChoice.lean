/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.CycleReadsDefs
import IsaWitness.ModelIface.Step.Agreement.Internal.CycleReads
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionPmuAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.ExceptionSErrorAgreement
import IsaWitness.ModelIface.Step.Agreement.Internal.FlagQueryAgreement
public import IsaWitness.ModelIface.Step.TwoRun.CyclePending
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice.Reads
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice.PmuShape
public import IsaWitness.ModelIface.Step.TwoRun.TpiPoll.PrefixProof

/-!
# `ModelIface.Step.TwoRun.CycleChoice`: reads-frame choice/occ agreement (D1712 WS8)

One generic reads-frame lemma (`choiceAgree_of_query_requires`): any memory-free Sail action `p`
satisfying both `RegisterQuery p` (depends only on `(regs, choiceState, choiceOcc)`) and
`ActionRequires reads p` (depends only on registers in `reads` under `SameNonRegs`) produces equal
results, equal `choiceState`, and equal `choiceOcc` from any two states agreeing on `reads`,
`choiceState`, and `choiceOcc` — regardless of differing secret memory, tags, or event logs.

Instantiated for:
* `TakePendingInterrupts req` returning `false` at EL0 (`pollLocs`), discharging `TpiChoicePair`;
* `PMUEvent PMU_EVENT_INST_SPEC` (`midLocs`), discharging `QuietChoicePair` for PMU;
* `SPEPreExecution ()` under `Debug.Off` (`midLocs`), discharging `QuietChoicePair` for SPE.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.UserView.CycleReads
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
namespace IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- Generic reads-frame bridge: `RegisterQuery p` + `ActionRequires reads p` yields equal return
value, equal `reads` registers, equal `choiceState`, and equal `choiceOcc`, ignoring `mem`/`tags`/
`events`. -/
theorem choiceAgree_of_query_requires {α : Type} {reads : List Loc} {p : SailM α}
    (hq : RegisterQuery p) (ha : ActionRequires reads p)
    {s₁ s₂ : State}
    (hreg : Agree reads s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    {v₁ v₂ : α} {t₁ t₂ : State}
    (h₁ : p s₁ = .ok v₁ t₁) (h₂ : p s₂ = .ok v₂ t₂) :
    v₁ = v₂ ∧ Agree reads t₁.regs t₂.regs ∧
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  let s₂' : State := { s₁ with regs := s₂.regs }
  have hrel := actionRequires_run ha (fun _ h => h) s₁ s₂' hreg rfl
  have hinp : queryInputs s₂' = queryInputs s₂ := by
    simp only [queryInputs, s₂', hcs, hocc]
  have hqr := (registerQuery_iff p).1 hq s₂' s₂ hinp
  rw [h₁] at hrel
  rw [h₂] at hqr
  cases hp : p s₂' with
  | error e u =>
    rw [hp] at hqr
    simp only [queryResult, Prod.mk.injEq] at hqr
    cases hqr.1
  | ok v' t₂' =>
    rw [hp] at hrel hqr
    simp only [ResRel] at hrel
    simp only [queryResult, queryInputs, Prod.mk.injEq, Except.ok.injEq] at hqr
    obtain ⟨hv', hregs', hcs', hocc'⟩ := hqr
    obtain ⟨hv₁, hagree₁, hsnr⟩ := hrel
    change { t₁ with regs := t₂'.regs } = t₂' at hsnr
    have hcs₁ : t₁.choiceState = t₂'.choiceState := by
      simpa using congrArg SequentialState.choiceState hsnr
    have hocc₁ : t₁.choiceOcc = t₂'.choiceOcc := by
      simpa using congrArg SequentialState.choiceOcc hsnr
    exact ⟨hv₁.trans hv', hregs' ▸ hagree₁, hcs₁.trans hcs', hocc₁.trans hocc'⟩

/-! ## `RegisterQuery` lemmas for PMU and interrupt-poll queries -/

private theorem query_writeReg {α : Type} (r : RegisterRef Regs α) (v : α) :
    RegisterQuery (writeReg r v) := by
  refine (registerQuery_iff _).2 fun s t h => ?_
  have hr : s.regs = t.regs := congrArg Prod.fst h
  have hcs : s.choiceState = t.choiceState := congrArg (fun x => x.2.1) h
  have hocc : s.choiceOcc = t.choiceOcc := congrArg (fun x => x.2.2) h
  simp only [PreSail.writeReg_apply, queryResult, queryInputs, hr, hcs, hocc]

private theorem query_feature (f : Feature) : RegisterQuery (IsFeatureImplemented f) := by
  refine (registerQuery_iff _).2 fun s t h => ?_
  have hr : s.regs = t.regs := congrArg Prod.fst h
  simp only [Exception.isFeatureImplemented_run, queryResult, h, hr]

private theorem query_getNumEventCounters : RegisterQuery (GetNumEventCounters ()) := by
  have heq : GetNumEventCounters () = (readReg Register.NUM_PMU_COUNTERS : SailM Int) := by
    unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
    simp (config := {decide := true}) only [↓reduceIte]
  rw [heq]
  exact queryClosed.readReg Register.NUM_PMU_COUNTERS (fun _ _ h => congrArg _ h)

local macro "q_step" : tactic =>
  `(tactic| repeat' (first
    | rl_heads queryClosed resolving (intros; subst_vars; rfl)
    | (apply query_writeReg)
    | (apply query_feature)
    | exact query_getNumEventCounters
    | ev_known_inst IsaWitness.Std.UserView.CycleReads.QueryAuto
    | ev_known_inst IsaWitness.ModelIface.Step.TwoRun.QAuto
    | rl_prims queryClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

theorem QAuto.ArmFull.Functions.HavePMUv3 (u : Unit) : RegisterQuery (HavePMUv3 u) := by
  cases u; unfold _root_.ArmFull.Functions.HavePMUv3; q_step

theorem QAuto.ArmFull.Functions.HavePMUv3ICNTR (u : Unit) : RegisterQuery (HavePMUv3ICNTR u) := by
  cases u; unfold _root_.ArmFull.Functions.HavePMUv3ICNTR; q_step

theorem QAuto.ArmFull.Functions.PMEVTYPER_read (n : Nat) : RegisterQuery (PMEVTYPER_read n) := by
  unfold _root_.ArmFull.Functions.PMEVTYPER_read; q_step

theorem QAuto.ArmFull.Functions.PMUEvent__2 (ev : BitVec 16) (incr i : Int) :
    RegisterQuery (PMUEvent__2 ev incr i) := by
  unfold _root_.ArmFull.Functions.PMUEvent__2; q_step

theorem QAuto.ArmFull.Functions.SPEEvent (ev : BitVec 16) : RegisterQuery (SPEEvent ev) := by
  unfold _root_.ArmFull.Functions.SPEEvent; q_step

theorem QAuto.ArmFull.Functions.HaveFeatNMI (u : Unit) : RegisterQuery (HaveFeatNMI u) := by
  cases u; unfold _root_.ArmFull.Functions.HaveFeatNMI; q_step

theorem QAuto.ArmFull.Functions.S1TranslationRegime__1 (u : Unit) :
    RegisterQuery (S1TranslationRegime__1 u) := by
  cases u; unfold _root_.ArmFull.Functions.S1TranslationRegime__1; q_step

theorem QAuto.ArmFull.Functions.SCTLR_read__1 (u : Unit) : RegisterQuery (SCTLR_read__1 u) := by
  cases u; unfold _root_.ArmFull.Functions.SCTLR_read__1; q_step

theorem QAuto.ArmFull.Functions.__GIC_InterruptPending (u : Unit) :
    RegisterQuery (__GIC_InterruptPending u) := by
  cases u; unfold _root_.ArmFull.Functions.__GIC_InterruptPending; q_step

theorem QAuto.ArmFull.Functions.IRQPending (u : Unit) : RegisterQuery (IRQPending u) := by
  cases u; unfold _root_.ArmFull.Functions.IRQPending; q_step

theorem QAuto.ArmFull.Functions.AArch64_PendingUnmaskedVirtualInterrupts (mask : BitVec 3) :
    RegisterQuery (AArch64_PendingUnmaskedVirtualInterrupts mask) := by
  unfold _root_.ArmFull.Functions.AArch64_PendingUnmaskedVirtualInterrupts; q_step

theorem QAuto.ArmFull.Functions.AArch64_PendingUnmaskedPhysicalInterrupts (mask : BitVec 3) :
    RegisterQuery (AArch64_PendingUnmaskedPhysicalInterrupts mask) := by
  unfold _root_.ArmFull.Functions.AArch64_PendingUnmaskedPhysicalInterrupts; q_step

private theorem pmuInstSpec_eq :
    PMUEvent PMU_EVENT_INST_SPEC =
      (do
        let _ ← (do
          if ← readReg Register.SPESampleInFlight then SPEEvent PMU_EVENT_INST_SPEC
          else pure () : SailM Unit)
        let disabled ← (do
          let pmcr ← readReg Register.PMCR_EL0
          if _get_PMCR_EL0_Type_E pmcr == 0#1 then
            let mdcr ← readReg Register.MDCR_EL2
            pure (_get_MDCR_EL2_Type_HPME mdcr == 0#1)
          else pure false : SailM Bool)
        if disabled then pure () else
          let counters ← GetNumEventCounters ()
          if counters != 0 then
            let mut u := ()
            for i in [0:counters - 1:1]i do
              let () := u
              u ← PMUEvent__2 PMU_EVENT_INST_SPEC 1 i
            pure u
          else pure () : SailM Unit) := by
  have h1 : (do
      if ← HaveAArch64 () then
        let _ ← HavePMUv3ICNTR ()
        pure false
      else pure false : SailM Bool) = pure false := by
    funext st
    simp only [bind, EStateM.bind, pure, EStateM.pure,
      IsaWitness.Std.Regime.haveAArch64_run, HavePMUv3ICNTR]
    cases IsaWitness.Std.Regime.haveAArch64 st.regs <;> rfl
  have h2 : ∀ {α β : Type} {c : Prop} [Decidable c] (x y : SailM α) (k : α → SailM β),
      ((if c then x else y) >>= k) = (if c then x >>= k else y >>= k) := by
    intro _ _ _ _ _ _ _; split <;> rfl
  have h3 : ∀ (p : SailM Unit), (p >>= fun _ => pure ()) = p := fun p => by
    have h : (fun _ : Unit => (pure () : SailM Unit)) = pure := by funext u; cases u; rfl
    rw [h, bind_pure]
  unfold PMUEvent PMUEvent__1
  simp only [show (PMU_EVENT_INST_SPEC == PMU_EVENT_INST_RETIRED) = false by decide,
    Bool.and_false, h1, bind_assoc, pure_bind, Bool.false_eq_true, ite_false, h2, h3]
  rfl

private theorem query_pmuInstSpec : RegisterQuery (PMUEvent PMU_EVENT_INST_SPEC) := by
  rw [pmuInstSpec_eq]
  q_step

/-! ## `ActionRequires pollLocs` for `AArch64_PendingUnmaskedVirtualInterrupts` -/

private theorem pollClosed : ClosedRL (Agree pollLocs)
    (fun {α : Type} (p : SailM α) => ActionRequires pollLocs p) :=
  actionRequires_closed pollLocs

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem actionRequires_weaken {α : Type} {r₁ r₂ : List Loc} {p : SailM α}
    (hsub : ∀ l ∈ r₁, l ∈ r₂) (h : ActionRequires r₁ p) : ActionRequires r₂ p := by
  unfold ActionRequires at h ⊢
  exact fun V hV => h V (fun l hl => hV l (hsub l hl))

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem poll_of_serror {α : Type} {p : SailM α}
    (h : ExceptionSErrorAgreement.EnableAgreement p) : ActionRequires pollLocs p :=
  actionRequires_weaken (fun _ hl => List.mem_cons_of_mem _ hl) h

private theorem poll_read_hcrx : ActionRequires pollLocs (readReg Register.HCRX_EL2) := by
  apply pollClosed.readReg Register.HCRX_EL2
  intro a b ha
  have loc := ha (.bBitVec_64 .HCRX_EL2) (List.mem_cons_self ..)
  exact @congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .HCRX_EL2).copy a b) b
    Register.HCRX_EL2.get loc

private theorem poll_read_pstate : ActionRequires pollLocs (readReg Register.PSTATE) :=
  poll_of_serror (by
    apply ExceptionSErrorAgreement.enableAgreementClosed.readReg Register.PSTATE
    intro a b ha
    exact allPstate_agree ha (fun l hl => List.mem_append_left _ (List.mem_append_right _ hl)))

private theorem poll_read_hcr_el2 : ActionRequires pollLocs (readReg Register.HCR_EL2) := by
  apply pollClosed.readReg Register.HCR_EL2
  intro a b ha
  have loc := ha (.bBitVec_64 .HCR_EL2) (by decide)
  exact @congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .HCR_EL2).copy a b) b
    Register.HCR_EL2.get loc

private theorem poll_read_scr_el3 : ActionRequires pollLocs (readReg Register.SCR_EL3) := by
  apply pollClosed.readReg Register.SCR_EL3
  intro a b ha
  have loc := ha (.bBitVec_64 .SCR_EL3) (by decide)
  exact @congrArg Regs (BitVec 64) ((Loc.bBitVec_64 .SCR_EL3).copy a b) b
    Register.SCR_EL3.get loc

private theorem poll_read_feat : ActionRequires pollLocs (readReg Register.FeatureImpl) := by
  apply pollClosed.readReg Register.FeatureImpl
  intro a b ha
  have loc := ha (.field .FeatureImpl) (by decide)
  exact @congrArg Regs _ ((Loc.field .FeatureImpl).copy a b) b
    Register.FeatureImpl.get loc

private theorem poll_virtualInterrupts (mask : BitVec 3) :
    ActionRequires pollLocs (AArch64_PendingUnmaskedVirtualInterrupts mask) := by
  unfold AArch64_PendingUnmaskedVirtualInterrupts
  repeat' (first
    | rl_heads pollClosed resolving (intros; subst_vars; rfl)
    | exact poll_read_hcrx
    | exact poll_read_pstate
    | exact poll_read_hcr_el2
    | exact poll_read_scr_el3
    | exact poll_read_feat
    | exact poll_of_serror (ExceptionSErrorAgreement.EnableAuto.ArmFull.Functions.EL2Enabled _)
    | exact poll_of_serror (ExceptionSErrorAgreement.EnableAuto.ArmFull.Functions.HaveFeatNMI _)
    | exact poll_of_serror (ExceptionSErrorAgreement.EnableAuto.ArmFull.Functions.SCTLR_read__1 _)
    | exact poll_of_serror (ExceptionSErrorAgreement.EnableAuto.ArmFull.Functions.HaveEL _)
    | exact poll_of_serror (ExceptionSErrorAgreement.EnableAuto.ArmFull.Functions.IsInHost _)
    | exact poll_of_serror (ExceptionSErrorAgreement.EnableAuto.ArmFull.Functions.ELUsingAArch32 _)
    | rl_prims pollClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm]))

/-! ## Three instantiated choice-agreement theorems -/

/-- `PMUEvent PMU_EVENT_INST_SPEC`: equal `choiceState` and `choiceOcc` from `Agree midLocs`. -/
private theorem midClosed : ClosedRL (Agree midLocs)
    (fun {α : Type} (p : SailM α) => ActionRequires midLocs p) :=
  actionRequires_closed midLocs

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem mem_mid_pmu {l : Loc}
    (h : l ∈ [.bBool .SPESampleInFlight, .bBitVec_64 .SPESampleEvents, .bBitVec_64 .MDCR_EL2,
      .bBitVec_64 .PMCR_EL0, .bInt .NUM_PMU_COUNTERS, .field .PMUEventAccumulator,
      .bVector_BitVec_64_32 .PMEVTYPER_EL0, .bVector_BitVec_32_31 ._PMEVTYPER]) :
    l ∈ midLocs :=
  List.mem_append_left _ (List.mem_append_right _ h)

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem mem_mid_regime {l : Loc} (h : l ∈ regimeReads) : l ∈ midLocs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

private theorem mid_read_loc {α : Type} (r : RegisterRef Regs α) (l : Loc) (hl : l ∈ midLocs)
    (hcopy : ∀ a b : Regs, r.get (l.copy a b) = r.get a) :
    ActionRequires midLocs (readReg r) :=
  midClosed.readReg r fun a b ha => (hcopy a b).symm.trans (congrArg r.get (ha l hl))

private theorem mid_write_single {α : Type} (dst : Loc) (r : RegisterRef Regs α) (value : α)
    (unique : ∀ l, overlap dst l = true → l = dst)
    (copy : ∀ a b, dst.copy (r.set value a) b = r.set value b) :
    ActionRequires midLocs (writeReg r value : SailM PUnit) := by
  unfold ActionRequires
  intro V _ s t ha hm
  refine ⟨rfl, ?_, sameNonRegs_regs _ _ _ _ hm⟩
  have hcopy_all : Agree V (dst.copy (r.set value s.regs) s.regs)
      (dst.copy (r.set value s.regs) t.regs) := by
    intro l hl
    cases he : overlap dst l with
    | true =>
      obtain rfl := unique l he
      rw [copy_src, copy_dst]
    | false =>
      have ha' := Loc.copy_frame dst l he (r.set value s.regs) s.regs l (by simp)
      have hb' := Loc.copy_frame dst l he (r.set value s.regs) t.regs l (by simp)
      exact agreeAt_trans (agreeAt_trans (agreeAt_symm ha') (ha l hl)) hb'
  simpa only [PreSail.writeReg_apply, copy] using hcopy_all

private theorem mid_feature (f : Feature) : ActionRequires midLocs (IsFeatureImplemented f) := by
  unfold ActionRequires
  intro V hV
  exact feature_agreement (hV _ (mem_mid_regime (by decide))) f

private theorem mid_read_pstate : ActionRequires midLocs (readReg Register.PSTATE) := by
  apply midClosed.readReg Register.PSTATE
  intro a b ha
  exact allPstate_agree ha (fun l hl =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hl)))

private theorem mid_elUsingAArch32 (el : BitVec 2) :
    ActionRequires midLocs (ELUsingAArch32 el) := by
  unfold ActionRequires
  intro V hV
  exact elUsingAny_agreement (fun _ hl => hV _ (mem_mid_regime hl)) el

private theorem mid_haveEL (el : BitVec 2) : ActionRequires midLocs (HaveEL el) := by
  unfold ActionRequires
  intro V hV
  exact haveEl_agreement (fun _ hl => hV _ (mem_mid_regime hl)) el

private theorem mid_usingAArch32 : ActionRequires midLocs (UsingAArch32 ()) := by
  unfold _root_.ArmFull.Functions.UsingAArch32 HaveAArch32 HaveAArch64
  repeat' (first
    | rl_heads midClosed resolving (intros; subst_vars; rfl)
    | exact mid_read_pstate
    | exact mid_elUsingAArch32 _
    | exact mid_haveEL _
    | exact mid_feature _
    | rl_prims midClosed resolving (intros; subst_vars; rfl))

private theorem mid_read_pmevtyper32 : ActionRequires midLocs (readReg Register._PMEVTYPER) :=
  mid_read_loc Register._PMEVTYPER (.bVector_BitVec_32_31 ._PMEVTYPER)
    (mem_mid_pmu (by decide)) (fun _ _ => rfl)

private theorem mid_read_pmevtyper64 : ActionRequires midLocs (readReg Register.PMEVTYPER_EL0) :=
  mid_read_loc Register.PMEVTYPER_EL0 (.bVector_BitVec_64_32 .PMEVTYPER_EL0)
    (mem_mid_pmu (by decide)) (fun _ _ => rfl)

private theorem mid_read_acc : ActionRequires midLocs (readReg Register.PMUEventAccumulator) :=
  mid_read_loc Register.PMUEventAccumulator (.field .PMUEventAccumulator)
    (mem_mid_pmu (by decide)) (fun _ _ => rfl)

private theorem mid_read_speEv : ActionRequires midLocs (readReg Register.SPESampleEvents) :=
  mid_read_loc Register.SPESampleEvents (.bBitVec_64 .SPESampleEvents)
    (mem_mid_pmu (by decide)) (fun _ _ => rfl)

private theorem mid_read_speInFlight :
    ActionRequires midLocs (readReg Register.SPESampleInFlight) :=
  mid_read_loc Register.SPESampleInFlight (.bBool .SPESampleInFlight)
    (mem_mid_pmu (by decide)) (fun _ _ => rfl)

private theorem mid_read_pmcr : ActionRequires midLocs (readReg Register.PMCR_EL0) :=
  mid_read_loc Register.PMCR_EL0 (.bBitVec_64 .PMCR_EL0)
    (mem_mid_pmu (by decide)) (fun _ _ => rfl)

private theorem mid_read_mdcr : ActionRequires midLocs (readReg Register.MDCR_EL2) :=
  mid_read_loc Register.MDCR_EL2 (.bBitVec_64 .MDCR_EL2)
    (mem_mid_pmu (by decide)) (fun _ _ => rfl)

private theorem mid_pmevtyper_read (n : Nat) : ActionRequires midLocs (PMEVTYPER_read n) := by
  unfold _root_.ArmFull.Functions.PMEVTYPER_read
  repeat' (first
    | rl_heads midClosed resolving (intros; subst_vars; rfl)
    | exact mid_read_pmevtyper32
    | exact mid_read_pmevtyper64
    | rl_prims midClosed resolving (intros; subst_vars; rfl))

private theorem mid_write_acc (v : Vector Int 31) :
    ActionRequires midLocs (writeReg Register.PMUEventAccumulator v : SailM Unit) :=
  mid_write_single (.field .PMUEventAccumulator) Register.PMUEventAccumulator v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq]) (fun _ _ => rfl)

private theorem mid_write_spe (v : BitVec 64) :
    ActionRequires midLocs (writeReg Register.SPESampleEvents v : SailM Unit) :=
  mid_write_single (.bBitVec_64 .SPESampleEvents) Register.SPESampleEvents v
    (fun l h => by cases l <;> simp_all [overlap, beq_iff_eq]) (fun _ _ => rfl)

private theorem mid_pmuEvent2 (ev : BitVec 16) (incr i : Int) :
    ActionRequires midLocs (PMUEvent__2 ev incr i) := by
  unfold _root_.ArmFull.Functions.PMUEvent__2 HavePMUv3
  repeat' (first
    | rl_heads midClosed resolving (intros; subst_vars; rfl)
    | exact mid_feature _
    | exact mid_usingAArch32
    | exact mid_pmevtyper_read _
    | exact mid_read_pmevtyper64
    | exact mid_read_acc
    | exact mid_write_acc _
    | rl_prims midClosed resolving (intros; subst_vars; rfl))

private theorem mid_speEvent (ev : BitVec 16) : ActionRequires midLocs (SPEEvent ev) := by
  unfold _root_.ArmFull.Functions.SPEEvent HaveStatisticalProfilingv1p4 HaveStatisticalProfilingv1p1
  repeat' (first
    | rl_heads midClosed resolving (intros; subst_vars; rfl)
    | exact mid_feature _
    | exact mid_read_speEv
    | exact mid_write_spe _
    | rl_prims midClosed resolving (intros; subst_vars; rfl))

private theorem mid_getNumEventCounters : ActionRequires midLocs (GetNumEventCounters ()) := by
  have heq : GetNumEventCounters () = (readReg Register.NUM_PMU_COUNTERS : SailM Int) := by
    unfold GetNumEventCounters __IMPDEF_integer ImpDefInt
    simp (config := {decide := true}) only [↓reduceIte]
  rw [heq]
  exact mid_read_loc Register.NUM_PMU_COUNTERS (.bInt .NUM_PMU_COUNTERS)
    (mem_mid_pmu (by decide)) (fun _ _ => rfl)

private theorem mid_pmuInstSpec : ActionRequires midLocs (PMUEvent PMU_EVENT_INST_SPEC) := by
  rw [pmuInstSpec_eq]
  refine midClosed.bind _ _ ?_ (fun _ => midClosed.bind _ _ ?_ (fun disabled =>
    iteG midClosed _ _ _ (midClosed.pure _) ?_))
  · exact midClosed.bind _ _ mid_read_speInFlight (fun b =>
      iteG midClosed _ _ _ (mid_speEvent _) (midClosed.pure _))
  · exact midClosed.bind _ _ mid_read_pmcr (fun pmcr =>
      iteG midClosed _ _ _
        (midClosed.bind _ _ mid_read_mdcr (fun _ => midClosed.pure _))
        (midClosed.pure _))
  · refine midClosed.bind _ _ mid_getNumEventCounters (fun counters =>
      iteG midClosed _ _ _ ?_ (midClosed.pure _))
    repeat' (first
      | rl_heads midClosed resolving (intros; subst_vars; rfl)
      | exact mid_pmuEvent2 _ _ _
      | rl_prims midClosed resolving (intros; subst_vars; rfl))

theorem pmuInstSpec_choice_agree {s₁ s₂ t₁ t₂ : State}
    (hreg : Agree midLocs s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : PMUEvent PMU_EVENT_INST_SPEC s₁ = .ok () t₁)
    (h₂ : PMUEvent PMU_EVENT_INST_SPEC s₂ = .ok () t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  have ha : ActionRequires midLocs (PMUEvent PMU_EVENT_INST_SPEC) := mid_pmuInstSpec
  obtain ⟨_, _, hcs', hocc'⟩ := choiceAgree_of_query_requires query_pmuInstSpec ha
    hreg hcs hocc h₁ h₂
  exact ⟨hcs', hocc'⟩

/-- `SPEPreExecution ()` under `Debug.Off`: equal `choiceState` and `choiceOcc` from
`Agree midLocs`. -/
theorem spePre_choice_agree {s₁ s₂ t₁ t₂ : State}
    (hoff₁ : Debug.Off s₁) (hoff₂ : Debug.Off s₂)
    (hreg : Agree midLocs s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : SPEPreExecution () s₁ = .ok () t₁)
    (h₂ : SPEPreExecution () s₂ = .ok () t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  obtain ⟨u₁, hu₁, -, -, -, -⟩ := hoff₁.speOff s₁ ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨u₂, hu₂, -, -, -, -⟩ := hoff₂.speOff s₂ ⟨rfl, rfl, rfl, rfl⟩
  unfold SPEPreExecution at h₁ h₂
  simp only [bind, EStateM.bind, hu₁, hu₂, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]
    at h₁ h₂
  cases h₁; cases h₂
  have ha : ActionRequires midLocs (StatisticalProfilingEnabled ()) :=
    actionRequires_weaken (fun _ hl => List.mem_append_right _ hl)
      (FlagQuery.statisticalProfilingQuery ())
  obtain ⟨_, _, hcs', hocc'⟩ := choiceAgree_of_query_requires
    (CycleReads.QueryAuto.ArmFull.Functions.StatisticalProfilingEnabled ()) ha
    hreg hcs hocc hu₁ hu₂
  exact ⟨hcs', hocc'⟩

open TpiPoll (tpiPoll64 tpi_false_eq_poll64)

private theorem query_tpiPoll64 (req : InterruptReq) : RegisterQuery (tpiPoll64 req) := by
  unfold tpiPoll64
  q_step

private theorem poll_physInterrupts (mask : BitVec 3) :
    ActionRequires pollLocs (AArch64_PendingUnmaskedPhysicalInterrupts mask) :=
  poll_of_serror (by
    open ExceptionSErrorAgreement.EnableAuto.ArmFull.Functions in
    exact AArch64_PendingUnmaskedPhysicalInterrupts mask)

private theorem requires_tpiPoll64 (req : InterruptReq) :
    ActionRequires pollLocs (tpiPoll64 req) := by
  unfold tpiPoll64
  repeat' (first
    | rl_heads pollClosed resolving (intros; subst_vars; rfl)
    | exact poll_read_pstate
    | exact poll_of_serror (ExceptionSErrorAgreement.EnableAuto.ArmFull.Functions.UsingAArch32 _)
    | exact poll_virtualInterrupts _
    | exact poll_physInterrupts _
    | rl_prims pollClosed resolving (intros; subst_vars; rfl))

/-- `TakePendingInterrupts req` returning `false` at EL0: equal `choiceState` and `choiceOcc`
from `Agree pollLocs`. -/
theorem takePending_false_choice_agree (req : InterruptReq) {s₁ s₂ t₁ t₂ : State}
    (hu₁ : Debug.UserCtx s₁) (hu₂ : Debug.UserCtx s₂)
    (hreg : Agree pollLocs s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : TakePendingInterrupts req s₁ = .ok false t₁)
    (h₂ : TakePendingInterrupts req s₂ = .ok false t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  have hp₁ := tpi_false_eq_poll64 req hu₁ h₁
  have hp₂ := tpi_false_eq_poll64 req hu₂ h₂
  obtain ⟨_, _, hcs', hocc'⟩ := choiceAgree_of_query_requires
    (query_tpiPoll64 req) (requires_tpiPoll64 req) hreg hcs hocc hp₁ hp₂
  exact ⟨hcs', hocc'⟩

end IsaWitness.ModelIface.Step.TwoRun

/-! ## `pmuShape ev`

`PMUEvent ev` without the `FEAT_PMUv3_ICNTR` instruction-counter tail, any event; the reads-frame
copy of `pmuInstSpec_choice_agree`. `PMUEvent INST_RETIRED` runs as it without
`FEAT_PMUv3_ICNTR` (`ModelIface.Arch.PmuRetired`). -/

namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.UserView.CycleReads
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
variable [IsaWitness.ModelIface.Step.StepFacts]

local macro "q_step" : tactic =>
  `(tactic| repeat' (first
    | rl_heads queryClosed resolving (intros; subst_vars; rfl)
    | (apply query_writeReg)
    | (apply query_feature)
    | exact query_getNumEventCounters
    | ev_known_inst IsaWitness.Std.UserView.CycleReads.QueryAuto
    | ev_known_inst IsaWitness.ModelIface.Step.TwoRun.QAuto
    | rl_prims queryClosed resolving (intros; subst_vars; rfl)
    | ev_unfold_head
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

private theorem query_pmuShape (ev : BitVec 16) : RegisterQuery (pmuShape ev) := by
  unfold pmuShape
  q_step

private theorem mid_pmuShape (ev : BitVec 16) : ActionRequires midLocs (pmuShape ev) := by
  unfold pmuShape
  refine midClosed.bind _ _ ?_ (fun _ => midClosed.bind _ _ ?_ (fun disabled =>
    iteG midClosed _ _ _ (midClosed.pure _) ?_))
  · exact midClosed.bind _ _ mid_read_speInFlight (fun b =>
      iteG midClosed _ _ _ (mid_speEvent _) (midClosed.pure _))
  · exact midClosed.bind _ _ mid_read_pmcr (fun pmcr =>
      iteG midClosed _ _ _
        (midClosed.bind _ _ mid_read_mdcr (fun _ => midClosed.pure _))
        (midClosed.pure _))
  · refine midClosed.bind _ _ mid_getNumEventCounters (fun counters =>
      iteG midClosed _ _ _ ?_ (midClosed.pure _))
    repeat' (first
      | rl_heads midClosed resolving (intros; subst_vars; rfl)
      | exact mid_pmuEvent2 _ _ _
      | rl_prims midClosed resolving (intros; subst_vars; rfl))

/-- `pmuShape ev`: equal `choiceState` and `choiceOcc` from `Agree midLocs`. -/
theorem pmuShape_choice_agree (ev : BitVec 16) {s₁ s₂ t₁ t₂ : State}
    (hreg : Agree midLocs s₁.regs s₂.regs)
    (hcs : s₁.choiceState = s₂.choiceState) (hocc : s₁.choiceOcc = s₂.choiceOcc)
    (h₁ : pmuShape ev s₁ = .ok () t₁) (h₂ : pmuShape ev s₂ = .ok () t₂) :
    t₁.choiceState = t₂.choiceState ∧ t₁.choiceOcc = t₂.choiceOcc := by
  obtain ⟨_, _, hcs', hocc'⟩ := choiceAgree_of_query_requires (query_pmuShape ev)
    (mid_pmuShape ev) hreg hcs hocc h₁ h₂
  exact ⟨hcs', hocc'⟩

end IsaWitness.ModelIface.Step.TwoRun
