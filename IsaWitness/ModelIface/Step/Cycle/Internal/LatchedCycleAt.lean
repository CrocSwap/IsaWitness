/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSErrorHandler
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleSError
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView
set_option autoImplicit false

private structure LatchedCycleAtFrames (P I E Selected Decode : State → Prop) : Prop where
  off : ∀ t, I t → Debug.Off t
  user : ∀ t, I t → Debug.UserCtx t
  cycle : ∀ t, I t → CycleReady t.regs
  btt : ∀ t, I t → BttNotReset t.regs
  entry : ∀ t, P t → I t
  draws : ∀ t req u, P t → cycleDraws t = .ok req u → P u
  noInterrupt : ∀ req t u, P t → TakePendingInterrupts req t = .ok false u → P u
  prefixK : Pres P userPrefix
  fetchAddrK : Pres P userFetchAddr
  fetchScope : ∀ t pc u, P t → userFetchAddr t = .ok pc u → FetchScope u
  fetchK : ∀ pc t, P t → CycleOutcomeReady I E
      ((__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) t)
  midK : ∀ enc w, Pres I (userMid enc w)
  midQ : ∀ enc w t, I t → NoME (userMid enc w) t
  selected : ∀ s w fetched t, P s →
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
    userMid .__A64 w fetched = .ok () t → Selected t
  decK : ∀ t, I t → Selected t → ThisInstrA64 t.regs → Decode t
  pmuK : Pres I (PMUEvent PMU_EVENT_INST_RETIRED)
  toEnd : ∀ t, I t → E t
  handlerE : ∀ enc w ex t, I t → E (stateOf (execHandler enc w ex t))
  endQ : ∀ t, E t → NoME userEnd t


/-- Common cycle frames with a decoder postcondition for the word recorded by
the actual fetch and instruction setup. -/
def LatchedCycleInvFor (P I E Selected Decode : State → Prop) : Prop :=
    (∀ t, I t → Debug.Off t) ∧
    (∀ t, I t → Debug.UserCtx t) ∧
    (∀ t, I t → CycleReady t.regs) ∧
    (∀ t, I t → BttNotReset t.regs) ∧
    (∀ t, P t → I t) ∧
    (∀ t req u, P t → cycleDraws t = .ok req u → P u) ∧
    (∀ req t u, P t → TakePendingInterrupts req t = .ok false u → P u) ∧
    (Pres P userPrefix) ∧
    (Pres P userFetchAddr) ∧
    (∀ t pc u, P t → userFetchAddr t = .ok pc u → FetchScope u) ∧
    (∀ pc t, P t → CycleOutcomeReady I E ((__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) t)) ∧
    (∀ enc w, Pres I (userMid enc w)) ∧
    (∀ enc w t, I t → NoME (userMid enc w) t) ∧
    (∀ s w fetched t, P s →
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
    userMid .__A64 w fetched = .ok () t → Selected t) ∧
    (∀ t, I t → Selected t → ThisInstrA64 t.regs → Decode t) ∧
    (Pres I (PMUEvent PMU_EVENT_INST_RETIRED)) ∧
    (∀ t, I t → E t) ∧
    (∀ enc w ex t, I t → E (stateOf (execHandler enc w ex t))) ∧
    (∀ t, E t → NoME userEnd t)

/-- Cycle readiness at the Sail real implementation used by the execution. -/
def LatchedCycleInvAt {real : Type} [SailReal real] (P I E Selected : State → Prop) : Prop :=
  LatchedCycleInvFor P I E Selected (fun t =>
    CycleOutcomeReady I E
      ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM Unit) t))

theorem latchedCycleInvAt_iff {real : Type} [SailReal real] (P I E Selected : State → Prop) :
    LatchedCycleInvAt (real := real) P I E Selected ↔
      LatchedCycleInvFor P I E Selected (fun t =>
        CycleOutcomeReady I E
          ((__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs) : SailM Unit)
           t)) :=
  Iff.rfl

private theorem LatchedCycleInvFor.toS {P I E Selected Decode : State → Prop}
    (inv : LatchedCycleInvFor P I E Selected Decode) : LatchedCycleAtFrames P I E Selected Decode :=
      by
  unfold LatchedCycleInvFor at inv
  obtain ⟨off, user, cycle, btt, entry, draws, noInt, pf, addr, scope, fetch, midK,
    midQ, selected, decK, pmu, ending, handler, epilogue⟩ := inv
  exact ⟨off, user, cycle, btt, entry, draws, noInt, pf, addr, scope, fetch, midK,
    midQ, selected, decK, pmu, ending, handler, epilogue⟩

theorem LatchedCycleInvFor.entry {P I E Selected Decode : State → Prop}
    (inv : LatchedCycleInvFor P I E Selected Decode) {t : State} (start : P t) : I t :=
  inv.toS.entry t start

theorem LatchedCycleInvFor.stepReady {P I E Selected Decode : State → Prop}
    (inv : LatchedCycleInvFor P I E Selected Decode) {t : State} (live : I t) : StepReady t :=
  ⟨inv.toS.off t live, inv.toS.user t live, inv.toS.cycle t live, inv.toS.btt t live⟩

/-- At the actual decoder invocation, the recorded word is the fetched word. -/
theorem LatchedCycleInvAt.decode_ready {real : Type} [SailReal real] {P I E Selected : State → Prop}
    (inv : LatchedCycleInvAt (real := real) P I E Selected)
    {s fetched t : State} {word : BitVec 32}
    (start : P s)
        (fetchedWord : (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok
         (.__A64, word) fetched)
    (setup : userMid .__A64 word fetched = .ok () t) (execution : I t) :
    CycleOutcomeReady I E ((__DecodeExecute (real := real) .__A64 word : SailM Unit) t) := by
  obtain ⟨encoding, recorded⟩ := userMid_instruction_of_ok word setup
  have frames := LatchedCycleInvFor.toS inv
  have outcome := frames.decK t execution (frames.selected s word fetched t start fetchedWord setup)
      encoding
  rwa [recorded] at outcome

set_option maxHeartbeats 2500000 in
/-- The concrete cycle retains the checked model frames while a release
supplies its prefetch and execution restrictions and the selected decoder. -/
theorem concrete_latched_cycleInvFor {P Extra Selected Decode : State → Prop}
    (prefetch : ∀ t, P t → CyclePreFetchReady t) (enter : ∀ t, P t → Extra t)
    (noInterrupt : ∀ req s t, P s → TakePendingInterrupts req s = .ok false t → P t)
    (preparedPrefix : Pres P userPrefix) (address : Pres P userFetchAddr)
    (fetchExtra : ∀ s word t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, word) t → Extra t)
    (fetchMissing : ∀ s, P s → fetchWord? s s.regs._PC = none →
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
        ((__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s))
    (midExtra : ∀ enc w, Pres Extra (userMid enc w))
    (selected : ∀ s w fetched t, P s →
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) fetched →
      userMid .__A64 w fetched = .ok () t → Selected t)
    (decode : ∀ t, CycleExecReady t ∧ Extra t → Selected t → ThisInstrA64 t.regs → Decode t)
    (pmuExtra : Pres Extra (PMUEvent PMU_EVENT_INST_RETIRED))
    (undef : ∀ s, CycleExecReady s ∧ Extra s →
      CycleEpilogueReady (stateOf (AArch64_UndefinedFault () s))) :
    LatchedCycleInvFor P (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady Selected Decode :=
      by
  unfold LatchedCycleInvFor
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, noInterrupt, preparedPrefix, address, ?_, ?_, ?_, ?_, selected,
          decode, ?_, ?_, ?_, ?_⟩
  · exact fun _ h => h.1.1.off
  · exact fun _ h => h.1.1.user
  · exact fun _ h => h.1.1.cycle
  · exact fun _ h => h.1.1.btt
  · exact fun t h => ⟨prefetch_to_exec (prefetch t h), enter t h⟩
  · exact fun _ _ _ h result => cycleDraws_pres h result
  · intro s pc t start actual
    obtain ⟨step, scope⟩ := (cyclePreFetchReady_iff s).1 (prefetch s start)
    exact (CycleAddress.userFetchAddr_ready step scope actual).2
  · intro pc s start
    have base := prefetch s start
    obtain ⟨step, scope⟩ := (cyclePreFetchReady_iff s).1 base
    rw [scoped_fetch_pc s scope pc]
    cases actual : fetchWord? s s.regs._PC with
    | none => exact fetchMissing s start actual
    | some word =>
      obtain ⟨t, result, after, cfg⟩ := fetch_success_ready_config s step scope word actual
      rw [result, cycleOutcomeReady_ok_iff]
      exact ⟨⟨after, nonSecure_of_config cfg (prefetch_to_exec base).2⟩, fetchExtra s word t start result⟩
  · intro enc word
    apply pres_of_success
    intro s ready
    obtain ⟨t, result, finish⟩ := mid_ready enc word s ready.1
    exact ⟨(), t, result, finish, pres_ok (midExtra enc word) ready.2 result⟩
  · intro enc w s ready
    obtain ⟨_, result, _⟩ := mid_ready enc w s ready.1
    exact noME_of_ok result
  · apply pres_of_success
    intro s ready
    obtain ⟨t, result, step, cfg⟩ := pmu_ready_config s ready.1.1 PMU_EVENT_INST_RETIRED
    exact ⟨(), t, result, ⟨step, nonSecure_of_config cfg ready.1.2⟩, pres_ok pmuExtra ready.2 result⟩
  · exact fun _ h => exec_to_end h.1
  · intro enc w ex s ready
    have a64 : UsingAArch32 () s = .ok false s :=
      Exception.usingAArch32_false s ready.1.1.user.aarch64 (by simp [ready.1.1.user.aa64el0])
    unfold execHandler
    by_cases trapped : ((IsSEE ex || IsUNDEFINED ex) || IsUNPREDICTABLE ex) = true
    · simpa only [trapped, ite_true, bind, EStateM.bind, a64, Bool.false_eq_true,
                  ite_false] using undef s ready
    · rw [ite_eq_right trapped]
      by_cases taken : IsExceptionTaken ex = true
      · rw [ite_eq_left taken]
        exact exec_to_end ready.1
      · rw [ite_eq_right taken]
        exact exec_to_end ready.1
  · exact fun _ h => userEnd_noModelError h

/-- Only actual cycle paths need an SError exclusion for the side-effecting phases. -/
theorem userBody_noSError_of_selected_decode_at {real : Type} [SailReal real]
    {P I E Selected : State → Prop}
    (ready : LatchedCycleInvAt (real := real) P I E Selected)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
    (handle : ∀ enc w ex t, I t → (∀ b, ex ≠ .Error_SError b) →
      AvoidsSErrorAt (execHandler enc w ex) t)
    (endReady : ∀ t, E t → CycleEpilogueReady t)
    (t : State) (pt : P t) : AvoidsSErrorAt (userBody (real := real)) t := by
  have hR := LatchedCycleInvFor.toS ready
  unfold userBody
  have it := hR.entry t pt
  obtain ⟨d0, t0, h0⟩ := userPrefix_ok t (hR.off t it) (hR.cycle t it).edesrZero
  refine avoidsSErrorBindAt (avoidsSErrorOfOk h0) fun draw start prefixRun => ?_
  have ps : P start := pres_ok hR.prefixK pt prefixRun
  let step : SailM Unit := do
    let pc ← userFetchAddr
    let fetched ← __FetchInstr pc
    userMid fetched.1 fetched.2
    __DecodeExecute (real := real) fetched.1 fetched.2
    PMUEvent PMU_EVENT_INST_RETIRED
  change AvoidsSErrorAt (sailTryCatch step (execHandler draw.1 draw.2) >>= fun _ => userEnd) start
  have stepReady : CycleOutcomeReady I E (step start) := by
    have address := presCycleReady_of_pres hR.fetchAddrK (fun u pu => hR.toEnd u (hR.entry u pu))
        start ps
    refine cycleOutcomeReady_bind hR.entry address fun pc u addr pu => ?_
    have scope := hR.fetchScope start pc u ps addr
    have pcAtFetch := userFetchAddr_val addr
    subst pc
    refine cycleOutcomeReady_bind (fun _ h => h) (hR.fetchK u.regs._PC u pu) fun fetched v actual iv
        => ?_
    obtain ⟨enc, opcode⟩ := fetched
    have a64 := scoped_fetch_encoding scope actual
    subst enc
    refine cycleOutcomeReady_bind (fun _ h => h)
      (presCycleReady_of_pres (hR.midK .__A64 opcode) hR.toEnd v iv) fun normal w setup iw => ?_
    cases normal
    exact cycleOutcomeReady_bind (fun _ h => h) (ready.decode_ready pu actual setup iw) fun _ z _ iz
        =>
      presCycleReady_of_pres hR.pmuK hR.toEnd z iz
  have stepSafe : AvoidsSErrorAt step start := by
    unfold step
    obtain ⟨pc0, t50, h50⟩ := userFetchAddr_ok start
    refine avoidsSErrorBindAt (avoidsSErrorOfOk h50) fun pc t5 h5 => ?_
    have p5 := pres_ok hR.fetchAddrK ps h5
    have scope := hR.fetchScope start pc t5 ps h5
    have hpc := userFetchAddr_val h5
    subst hpc
    refine avoidsSErrorBindAt ?_ fun f t6 h6 => ?_
    · cases hw : fetchWord? t5 t5.regs._PC with
      | none => exact fetch t5 p5 scope hw
      | some w =>
        obtain ⟨u, -, -, -, hf, -⟩ := fetchProducer t5 scope w hw
        exact avoidsSErrorOfOk hf
    have i6 : I t6 := by simpa only [h6, CycleOutcomeReady] using hR.fetchK t5.regs._PC t5 p5
    rcases f with ⟨enc, w⟩
    have actual := scoped_fetch_encoding scope h6
    subst enc
    refine avoidsSErrorBindAt (userMid_noSError _ _ _) fun normal t7 h7 => ?_
    cases normal
    have i7 := pres_ok (hR.midK _ _) i6 h7
    obtain ⟨encoding, recorded⟩ := userMid_instruction_of_ok w h7
    have decoded : AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 w) t7 := by
      simpa only [recorded] using decode t7 i7 (hR.selected _ _ _ _ p5 h6 h7) encoding
    refine avoidsSErrorBindAt decoded fun _ t8 h8 => ?_
    have decoderReady := ready.decode_ready p5 h6 h7 i7
    rw [h8] at decoderReady
    have i8 := cycleOutcomeReady_ok_iff.1 decoderReady
    obtain ⟨u, hu, -⟩ :=
      Debug.Off.pmu_quiet t8 (hR.off t8 i8) (hR.user t8 i8) PMU_EVENT_INST_RETIRED
    exact avoidsSErrorOfOk hu
  have finish (after : State) (he : E after) : AvoidsSErrorAt userEnd after := by
    obtain ⟨final, normal⟩ := userEnd_ok_of_ready (endReady after he)
    exact avoidsSErrorOfOk normal
  refine avoidsSErrorBindAt (avoidsSErrorCatchAt ?_) fun _ after caught => finish after ?_
  · intro ex before failed
    by_cases taken : IsExceptionTaken ex = true
    · exact avoidsSErrorOfOk (execHandler_exceptionTaken draw.1 draw.2 ex before taken)
    · have atError := stepReady
      rw [failed] at atError
      exact handle _ _ _ _ (by simpa only [CycleOutcomeReady, ite_eq_right taken] using atError)
        (fun b eq => stepSafe b before (eq ▸ failed))
  · rcases tryCatch_ok caught with normal | ⟨ex, before, failed, handled⟩
    · exact hR.toEnd after (by simpa only [normal, CycleOutcomeReady] using stepReady)
    · have atError := stepReady
      rw [failed] at atError
      by_cases taken : IsExceptionTaken ex = true
      · rw [execHandler_exceptionTaken draw.1 draw.2 ex before taken] at handled
        have same := (EStateM.Result.ok.inj handled).2
        rw [← same]
        simpa only [CycleOutcomeReady, ite_eq_left taken] using atError
      · have atHandler : I before :=
        by simpa only [CycleOutcomeReady, ite_eq_right taken] using atError
        have phase := hR.handlerE draw.1 draw.2 ex before atHandler
        rwa [handled] at phase

theorem cycleTry_noSError_of_cycle_frames {real : Type} [SailReal real]
    {P I E Selected Decode : State → Prop}
    (ready : LatchedCycleInvFor P I E Selected Decode)
    (pending : ∀ req s, P s → AvoidsSErrorAt (TakePendingInterrupts req) s)
    (body : ∀ s, P s → AvoidsSErrorAt (userBody (real := real)) s) :
    NoSErrorStep (real := real) P := by
  have frames := ready.toS
  apply (noSErrorStep_iff P).2
  intro s req t hs drawn
  have ht := frames.draws s req t hs drawn
  rw [cycleTry_eq]
  refine avoidsSErrorBindAt (pending req t ht) fun taken after intr => ?_
  cases taken with
  | true =>
    simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using avoidsSErrorPureAt () after
  | false =>
    have hp := frames.noInterrupt req t after ht intr
    have noReset := branchType_ne_reset_bool (frames.btt after (frames.entry after hp))
    simp only [Bool.not_false, ↓reduceIte]
    refine avoidsSErrorBindAt (avoidsSErrorReadAt Register.Branchtypetaken after) fun old state read
        => ?_
    have performed : (readReg Register.Branchtypetaken : SailM BranchType) after =
        .ok (Register.Branchtypetaken.get after.regs) after := rfl
    rw [performed] at read
    cases read
    simpa only [noReset, Bool.false_eq_true, ↓reduceIte, pure_bind] using body after hp

/-- The actual cycle uses the checked Undefined handler. The remaining
exception-class exclusions belong to fetch, decode and pending interrupts. -/
theorem cycleTry_noSError_of_selected_decode_at {real : Type} [SailReal real]
    {P I Selected : State → Prop}
    (ready : LatchedCycleInvAt (real := real) P I CycleEpilogueReady Selected)
    (pending : ∀ req t, P t → AvoidsSErrorAt (TakePendingInterrupts req) t)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs))
          t) :
    NoSErrorStep (real := real) P := by
  apply cycleTry_noSError_of_cycle_frames (real := real) ready pending
  apply userBody_noSError_of_selected_decode_at (real := real) ready fetch decode
  · intro enc word ex s phase incoming
    have live := LatchedCycleInvFor.stepReady ready phase
    exact a64ExecHandler_noSError_of_undef enc word ex s live.user
      (a64Undef_noSError s live.user live.btt) incoming
  · exact fun _ h => h

end IsaWitness.Std.UserView
end
