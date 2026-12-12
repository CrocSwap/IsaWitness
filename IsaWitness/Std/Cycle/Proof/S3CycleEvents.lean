/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.Cycle.Proof.S3FetchWord
public import IsaWitness.Std.Cycle.Proof.PilotAddImm
public import IsaWitness.Std.Cycle.Proof.S3PartsSat
public import IsaWitness.Std.Cycle.Proof.S3Retire
public import IsaWitness.Std.Cycle.Proof.S3PartMidRetire
public import IsaWitness.Std.Cycle.Proof.S5EndOfInstr
public import IsaWitness.Std.UserView.Cycle.Internal.CycleBtt
import all IsaWitness.Std.Cycle.Proof.S3Fetch
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-!
# S3 cycle events (lane A census A49, part a): the cycle's non-execute segments append no events

The bytes a real cycle observes (`Leak.runBytes s t`) should be those of the executed program run. This file proves
the event facts for the segments around the fetch and the execution: the prefix up to the fetch (`ReachFetch`) and
`userMid` leave the event log unchanged.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView IsaWitness.Std.UserView.CyclePrefix IsaWitness.Std.UserView.CycleAddress
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Tools.ProjectionFrame
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The prefix appends no events**: the real run from the cycle start to the fetch keeps the event log. -/
theorem reachFetch_events (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : S3HypBase inv s c acc) {s4 : State} {drawn : __InstrEnc × BitVec 32} (hreach : ReachFetch s s4 drawn) :
    s4.events = s.events := by
  obtain ⟨req, s0, s1, s2, s3, hdraws, hpend, hreset, hpref, haddr⟩ := hreach
  have hs0 : s0 = s := cycleDraws_state hdraws
  subst hs0
  have hStep0 : StepReady s0 := userReadyCycle_to_stepReady h.ready h.hnoReset
  have hSame1 := takePending_false_same hStep0.user.aarch64 hpend
  have hStep1 : StepReady s1 := takePending_false_stepReady hStep0 hpend
  have hs2 : s2 = s1 := by
    rw [resetCheck_notReset s1 hStep1.btt] at hreset
    exact (EStateM.Result.ok.inj hreset).2.symm
  subst hs2
  have hsPrefEq : s3 = W CyclePrefix.pipeRegister () s2 :=
    CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hpref
  have hStepPref : StepReady s3 := by rw [hsPrefEq]; exact CyclePrefix.stepReady_Pipe s2 hStep1
  have hAddrRun := userFetchAddr_run s3 hStepPref.user.aarch64
  have hs4 : s4 = { s3 with regs := { s3.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } :=
    (EStateM.Result.ok.inj (haddr.symm.trans hAddrRun)).2
  rw [hs4]
  change s3.events = s0.events
  rw [hsPrefEq]
  exact hSame1.2.2.2

/-- **`userMid` appends no events** (any encoding), from an execution-ready state. -/
theorem userMid_events (s : State) (enc : __InstrEnc) (w : BitVec 32) (hStep : StepReady s) {t : State}
    (h : userMid enc w s = .ok () t) : t.events = s.events := by
  have emulator : __CheckForEmulatorTermination enc w s = .ok () s := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) s =
        .ok none s := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get s.regs) s = _
      rw [show Register.__emulator_termination_opcode.get s.regs = none from hStep.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, hPmu, hMemA, hTagsA, hEvA, _, hRestA⟩ :=
    Debug.Off.pmu_quiet s hStep.off hStep.user PMU_EVENT_INST_SPEC
  have hDbgA := success_projection CycleExecuteFrames.readinessDebug _
    (pmu_readinessDebug PMU_EVENT_INST_SPEC) s a () hPmu
  have hStepA := stepReady_of_quiet hStep hMemA hTagsA hEvA hRestA hDbgA
  let aFlags : State := { a with
    regs := Register.__ExclusiveMonitorSet.set false (Register.__BranchTaken.set false a.regs) }
  have hStepFlags : StepReady aFlags := by
    have heq : W bookkeepingReg aFlags.regs a = aFlags := by
      simp [W, bookkeepingReg, aFlags, Register.__ExclusiveMonitorSet, Register.__BranchTaken,
        Regs.ref_Bool, UserView.LocAlg.regmap_set_self]
      all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
    rw [← heq]; exact stepReady_bookkeeping _ _ hStepA
  obtain ⟨cond, hCond⟩ := CycleExecuteFrames.defaultCondition aFlags enc
  let b : State := bumpState 7631 aFlags
  have hStepB : StepReady b := stepReady_of_same (s := aFlags) (t := b) ⟨rfl, rfl, rfl, rfl⟩ hStepFlags
  let bRec : State := { b with
    regs := Register.__currentCond.set cond (Register.__ThisInstr.set w (Register.__ThisInstrEnc.set enc b.regs)) }
  have hStepRec : StepReady bRec := by
    have heq : W bookkeepingReg bRec.regs b = bRec := by
      simp [W, bookkeepingReg, bRec, Register.__currentCond, Register.__ThisInstr,
        Register.__ThisInstrEnc, Regs.ref_BitVec_4, Regs.ref_BitVec_32, UserView.LocAlg.regmap_set_self]
      all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)
    rw [← heq]; exact stepReady_bookkeeping _ _ hStepB
  obtain ⟨sMidPre, hSpe, -, -, hEvM, -, -⟩ := Debug.Off.spePre_quiet bRec hStepRec.off
  have hMidRun : userMid enc w s = .ok () sMidPre := by
    unfold userMid
    simp only [bind, EStateM.bind, emulator, hPmu]
    change ((__DefaultCond enc >>= fun c =>
      __SetThisInstrDetails enc w c >>= fun _ => SPEPreExecution ()) aFlags) = _
    simp only [bind, EStateM.bind, hCond]
    have hDet : __SetThisInstrDetails enc w cond b = .ok () bRec := rfl
    rw [hDet]
    exact hSpe
  have ht : t = sMidPre := (EStateM.Result.ok.inj (h.symm.trans hMidRun)).2
  subst ht
  rw [hEvM]
  exact hEvA

/-- **Satisfiability witnesses** (the ADD pilot chain, `s3_reachExec_sat`). -/
theorem reachFetch_events_sat :
    ∃ inv s c acc s4 drawn, S3HypBase inv s c acc ∧ ReachFetch s s4 drawn ∧ s4.events = s.events := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, d, hB, hR, -⟩ := s3_reachExec_sat
  obtain ⟨s4, hreach, -, -⟩ := hR
  exact ⟨inv, s, c, acc, s4, drawn, hB, hreach, reachFetch_events inv s c acc hB hreach⟩

theorem userMid_events_sat :
    ∃ (s : State) (enc : __InstrEnc) (w : BitVec 32) (t : State), StepReady s ∧ userMid enc w s = .ok () t ∧
      t.events = s.events := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, d, hB, hR, -⟩ := s3_reachExec_sat
  obtain ⟨s4, hreach, -, -⟩ := hR
  have hStep4 : StepReady s4 := (s4_chain inv s c acc hB hB.hnoReset s4 drawn hreach).2.1
  obtain ⟨t, hrun, -⟩ := userMid_details s4 .__A64 w hStep4
  exact ⟨s4, .__A64, w, t, hStep4, hrun, userMid_events s4 .__A64 w hStep4 hrun⟩

end

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
source_success_projection_frame userEndTail_eventsFrame : IsaWitness.Std.UserView.userEndTail
  using (fun s : State => s.events)

public section

/-- **`userEnd` appends no events** when no SPE sample is in flight (as `Debug.Off` gives). -/
theorem userEnd_events {s t : State} (idle : Register.SPESampleInFlight.get s.regs = false)
    (h : userEnd s = .ok () t) : t.events = s.events := by
  rw [userEnd_split] at h
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle] at h
  exact userEndTail_eventsFrame s () t h

/-- **Retirement appends no events**: the retired-instruction PMU event and `userEnd`, from a ready state. -/
theorem retire_events {sR sP t : State} (hstep : StepReady sR)
    (hP : (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP) (hE : userEnd sP = .ok () t) :
    t.events = sR.events := by
  obtain ⟨sP', hrun, -, -, hev, -, -⟩ := Debug.Off.pmu_quiet sR hstep.off hstep.user PMU_EVENT_INST_RETIRED
  obtain ⟨sP'', hrun', hstepP, -⟩ := pmu_ready_config sR hstep PMU_EVENT_INST_RETIRED
  have e1 : sP' = sP := (EStateM.Result.ok.inj (hrun.symm.trans hP)).2
  have e2 : sP'' = sP := (EStateM.Result.ok.inj (hrun'.symm.trans hP)).2
  subst e1; subst e2
  rw [userEnd_events hstepP.off.speIdle hE, hev]

/-- **A49(b), the fetch (burn-5, decisions 269, 277)**: from a cycle start meeting `S3HypBase` (with the EL2&0
regime, as the data-side `DataMemCtrl`), at the real pre-fetch state `s4` the fetch `__FetchInstr` at the PC only
appends events, and none of them is an explicit data access (instruction fetch and translation-table-walk reads,
translation markers, exception entry). Stated on every result (`.ok`, fetch abort, PC alignment): lane A needs the
success path (`CycleOutcome.instr`) and the fetch-entry path (`PendingStep` at `n = 0`). Decision 277: the walk and
payload reads avoid the model's GIC page by `S3HypBase.tr` (`InScope.descMem`, `.mapped.allOk`). -/
def FetchNoDataEvents : Prop :=
  ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor), S3HypBase inv s c acc →
    Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 →
    ∀ s4 drawn, ReachFetch s s4 drawn →
      Leak.EventsPrefix s4 (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4)) ∧
      Leak.dataVATraceV2
        (Leak.eventDelta s4 (resultState ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4))) = []

/-- A successful A64 fetch from the real pre-fetch state was at an aligned PC (the misaligned path raises). -/
theorem fetchOk_aligned (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (h : S3HypBase inv s c acc) (s4 : State) (drawn : __InstrEnc × BitVec 32) (hreach : ReachFetch s s4 drawn)
    (w : BitVec 32) (sF : State)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF) :
    s.regs._PC.toNat % 4 = 0 := by
  have hsync := h.syncCfg
  have hsec := h.nonSecure
  obtain ⟨hU4, -, hPC, -, hFI, -, -, -, -, hSCR4, hIT4⟩ :=
    s4_chain inv s c acc h h.hnoReset s4 drawn hreach
  have hsec4 : UserView.NonSecureCycle s4.regs := by
    have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI]
    unfold UserView.NonSecureCycle at hsec ⊢
    exact ⟨by rw [hfeat]; exact hsec.1, by simpa only [Regime.haveEL, hfeat] using hsec.2.1,
      by rw [hSCR4]; exact hsec.2.2⟩
  have hsync4 : CycleSynchronousEntryConfig s4.regs := by
    have hfeat : ∀ f, featureAt s4.regs f = featureAt s.regs f := fun f => by simp [featureAt, hFI]
    have hl := hsync.1
    exact ⟨⟨by rw [hfeat]; exact hl.1, by rw [hfeat]; exact hl.2.1,
      ⟨by rw [hfeat]; exact hl.2.2.1.1, by rw [hfeat]; exact hl.2.2.1.2.1, by rw [hfeat]; exact hl.2.2.1.2.2⟩,
      by rw [hfeat]; exact hl.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.1, by rw [hfeat]; exact hl.2.2.2.2.2.2.1,
      by rw [hfeat]; exact hl.2.2.2.2.2.2.2.1,
      hU4.implementationParameters⟩,
      by rw [hfeat]; exact hsync.2.1,
      by rw [hfeat]; exact hsync.2.2⟩
  by_cases hal : s.regs._PC.toNat % 4 = 0
  · exact hal
  exfalso
  obtain ⟨tE, hE, -⟩ := fetchAlign_entry s4 hU4 (by rw [hPC]; exact hal) hsync4 hsec4 hIT4
  rw [hPC, hF] at hE
  cases hE

private theorem eventDelta_nil_of_eq {s t : State} (h : t.events = s.events) : Leak.eventDelta s t = [] :=
  Leak.eventDelta_of_append (δ := []) (by rw [h, List.append_nil])

/-- **A49, the assembly (instruction path)**: given the fetch fact (A49(b), `FetchNoDataEvents`), the real cycle's
explicit data trace from `s` is the trace of the decode-execute segment `sX → sD` (which contains any SEE-retry
first run as well as the executing program). The segment and end facts are inputs: `hDE` from
`Leak.decodeExecuteA64_eventsPrefix` (any result of `__DecodeExecute`), `hRet` from the cycle end: `retire_events` on
the normal path, `userEnd_events` after a taken exception, the entry handler on the undefined path. -/
theorem cycle_dataTrace_instr (hFD : FetchNoDataEvents) (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor) (H : S3HypBase inv s c acc)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) {s4 sF sX sD t : State} {drawn : __InstrEnc × BitVec 32}
    {w : BitVec 32} (hreach : ReachFetch s s4 drawn)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF)
    (hmid : userMid .__A64 w sF = .ok () sX)
    (hDE : Leak.EventsPrefix sX sD)
    (hRet : Leak.EventsPrefix sD t ∧ Leak.dataVATraceV2 (Leak.eventDelta sD t) = []) :
    Leak.EventsPrefix s t ∧ Leak.dataVATraceV2 (Leak.eventDelta s t) = Leak.dataVATraceV2 (Leak.eventDelta sX sD) := by
  obtain ⟨hU4, hStep4, hPC, -, -, -, -, hFW, hScopeT, -, -⟩ :=
    s4_chain inv s c acc H H.hnoReset s4 drawn hreach
  have hal : s.regs._PC.toNat % 4 = 0 := fetchOk_aligned inv s c acc H s4 drawn hreach w sF hF
  have hIn : Translate.InScope s s.regs._PC acc c := by cases H.tr <;> assumption
  have scope0 : FetchScope s :=
    ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1, ⟨acc, c, H.hacc, hIn⟩⟩
  have scope4 := hScopeT scope0
  -- the fetch
  have hfd := hFD inv s c acc H hreg s4 drawn hreach
  rw [hF] at hfd
  obtain ⟨hP4F0, hD4F0⟩ := hfd
  -- the ready state after the fetch, for userMid
  have hw := fetchWord_of_fetchOk inv s c acc H s4 drawn hreach w sF hF
  have hw4 : fetchWord? s4 s4.regs._PC = some w := by rw [hFW, hPC]; exact hw
  obtain ⟨sF', hF', hStepF, -⟩ := CycleExecuteFrames.fetch_success_ready_config s4 hStep4 scope4 w hw4
  rw [hPC] at hF'
  have hsF : sF' = sF := (EStateM.Result.ok.inj (hF'.symm.trans hF)).2
  subst hsF
  have hP4F : Leak.EventsPrefix s4 sF' := hP4F0
  have hD4F : Leak.dataVATraceV2 (Leak.eventDelta s4 sF') = [] := hD4F0
  have hEvX : sX.events = sF'.events := userMid_events sF' .__A64 w hStepF hmid
  have hEv4 : s4.events = s.events := reachFetch_events inv s c acc H hreach
  -- compose
  have hPs4 : Leak.EventsPrefix s s4 := Leak.EventsPrefix.of_eq hEv4
  have hPFX : Leak.EventsPrefix sF' sX := Leak.EventsPrefix.of_eq hEvX
  have hPDt : Leak.EventsPrefix sD t := hRet.1
  have hPsF : Leak.EventsPrefix s sF' := hPs4.trans hP4F
  have hPsX : Leak.EventsPrefix s sX := hPsF.trans hPFX
  have hPsD : Leak.EventsPrefix s sD := hPsX.trans hDE
  refine ⟨hPsD.trans hPDt, ?_⟩
  rw [Leak.EventsPrefix.eventDelta_append hPsD hPDt, Leak.EventsPrefix.eventDelta_append hPsX hDE,
    Leak.EventsPrefix.eventDelta_append hPsF hPFX, Leak.EventsPrefix.eventDelta_append hPs4 hP4F,
    eventDelta_nil_of_eq hEv4, eventDelta_nil_of_eq hEvX]
  simp only [Leak.dataVATraceV2_append, hD4F, hRet.2, List.nil_append, List.append_nil]

/-- `hRet` for the normal and taken-at-EL0 ends, from an events-keeping end. -/
theorem endNoData_of_events {sD t : State} (h : t.events = sD.events) :
    Leak.EventsPrefix sD t ∧ Leak.dataVATraceV2 (Leak.eventDelta sD t) = [] :=
  ⟨Leak.EventsPrefix.of_eq h, by rw [eventDelta_nil_of_eq h]; exact Leak.dataVATraceV2_nil⟩

/-- **A49, the fetch-entry path** (`PendingStep` at `n = 0`, decision 267 amendment): a cycle whose fetch raises
(instruction abort or PC alignment) observes no explicit data, given the fetch fact and an end segment that appends
none (the exception entry: `Exception.takeException_events`). -/
theorem cycle_dataTrace_fetchEntry (hFD : FetchNoDataEvents) (inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor) (H : S3HypBase inv s c acc)
    (hreg : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) {s4 tE t : State}
    {drawn : __InstrEnc × BitVec 32} {e : Sail.Error ArmFull.exception} (hreach : ReachFetch s s4 drawn)
    (hF : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .error e tE)
    (hEnd : Leak.EventsPrefix tE t ∧ Leak.dataVATraceV2 (Leak.eventDelta tE t) = []) :
    Leak.EventsPrefix s t ∧ Leak.dataVATraceV2 (Leak.eventDelta s t) = [] := by
  have hfd := hFD inv s c acc H hreg s4 drawn hreach
  rw [hF] at hfd
  obtain ⟨hP4E0, hD4E0⟩ := hfd
  have hP4E : Leak.EventsPrefix s4 tE := hP4E0
  have hD4E : Leak.dataVATraceV2 (Leak.eventDelta s4 tE) = [] := hD4E0
  have hEv4 : s4.events = s.events := reachFetch_events inv s c acc H hreach
  have hPs4 : Leak.EventsPrefix s s4 := Leak.EventsPrefix.of_eq hEv4
  have hPsE : Leak.EventsPrefix s tE := hPs4.trans hP4E
  refine ⟨hPsE.trans hEnd.1, ?_⟩
  rw [Leak.EventsPrefix.eventDelta_append hPsE hEnd.1, Leak.EventsPrefix.eventDelta_append hPs4 hP4E,
    eventDelta_nil_of_eq hEv4]
  simp only [Leak.dataVATraceV2_append, hD4E, hEnd.2, List.nil_append]

/-- From a ready pre-fetch state in fetch scope whose word view answers `w`, the fetch returns `w` at a ready state. -/
theorem fetchOk_of_word (s : State) (hStep : StepReady s) (scope : FetchScope s) (w : BitVec 32)
    (hw : fetchWord? s s.regs._PC = some w) :
    ∃ sF, (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) sF ∧ StepReady sF := by
  obtain ⟨sF, hrun, hstep, -⟩ := CycleExecuteFrames.fetch_success_ready_config s hStep scope w hw
  exact ⟨sF, hrun, hstep⟩

/-- `userMid` succeeds from a ready state. -/
theorem userMid_ok (s : State) (enc : __InstrEnc) (w : BitVec 32) (hStep : StepReady s) :
    ∃ t, userMid enc w s = .ok () t := by
  obtain ⟨t, hrun, -⟩ := userMid_details s enc w hStep
  exact ⟨t, hrun⟩

/-! ### Satisfiability witnesses (ADD pilot chain: `s3_reachExec_sat`, `s3_partMidRetire_sat`) -/

theorem retire_events_sat :
    ∃ sR sP t : State, StepReady sR ∧ (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP ∧
      userEnd sP = .ok () t ∧ t.events = sR.events := by
  obtain ⟨-, -, -, -, -, sX, -, -, -, -, hstep, -, -, sP, t, hpmu, hend, -⟩ := s3_partMidRetire_sat
  exact ⟨sX, sP, t, hstep, hpmu, hend, retire_events hstep hpmu hend⟩

theorem userEnd_events_sat :
    ∃ s t : State, Register.SPESampleInFlight.get s.regs = false ∧ userEnd s = .ok () t ∧ t.events = s.events := by
  obtain ⟨-, -, -, -, -, sX, -, -, -, -, hstep, -, -, sP, t, hpmu, hend, -⟩ := s3_partMidRetire_sat
  obtain ⟨sP', hrun', hstepP, -⟩ := pmu_ready_config sX hstep PMU_EVENT_INST_RETIRED
  have e : sP' = sP := (EStateM.Result.ok.inj (hrun'.symm.trans hpmu)).2
  subst e
  exact ⟨sP', t, hstepP.off.speIdle, hend, userEnd_events hstepP.off.speIdle hend⟩

theorem fetchOk_aligned_sat :
    ∃ inv s c acc s4 drawn w sF, S3HypBase inv s c acc ∧ ReachFetch s s4 drawn ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF ∧
      s.regs._PC.toNat % 4 = 0 := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, -, hB, hR, -⟩ := s3_reachExec_sat
  obtain ⟨s4, hreach, hF, -⟩ := hR
  exact ⟨inv, s, c, acc, s4, drawn, w, sF, hB, hreach, hF, fetchOk_aligned inv s c acc hB s4 drawn hreach w sF hF⟩

/-- The hypotheses of `cycle_dataTrace_instr` other than `FetchNoDataEvents` (A49(b), pending) hold together. -/
theorem cycle_dataTrace_instr_premises_sat :
    ∃ inv s c acc s4 sF sX drawn w, S3HypBase inv s c acc ∧ ReachFetch s s4 drawn ∧
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s4 = .ok (.__A64, w) sF ∧
      userMid .__A64 w sF = .ok () sX ∧ Leak.EventsPrefix sX sX ∧
      (Leak.EventsPrefix sX sX ∧ Leak.dataVATraceV2 (Leak.eventDelta sX sX) = []) := by
  obtain ⟨inv, s, c, acc, sF, sX, drawn, w, -, hB, hR, -⟩ := s3_reachExec_sat
  obtain ⟨s4, hreach, hF, hmid⟩ := hR
  exact ⟨inv, s, c, acc, s4, sF, sX, drawn, w, hB, hreach, hF, hmid, Leak.EventsPrefix.refl _,
    endNoData_of_events rfl⟩

end

end IsaWitness.Std.Cycle.Proof
