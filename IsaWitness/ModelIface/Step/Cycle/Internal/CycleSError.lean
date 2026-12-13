/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEncoding
public import IsaWitness.ModelIface.Step.Cycle.Internal.LatchedCycleInv
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleNoME
import IsaWitness.ModelIface.Step.Cycle.Internal.LatchedCycleInv
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- The assertion excludes SError but permits an unrelated architectural or model error. -/
def AvoidsSErrorAt {α : Type} (action : SailM α) (s : State) : Prop :=
  ∀ (iesb : Bool) (t : State), action s ≠ .error (.User (.Error_SError iesb)) t

theorem avoidsSErrorBindAt {α β : Type} {action : SailM α} {next : α → SailM β} {s : State}
    (first : AvoidsSErrorAt action s)
    (rest : ∀ a t, action s = .ok a t → AvoidsSErrorAt (next a) t) :
    AvoidsSErrorAt (action >>= next) s := by
  intro iesb t
  change EStateM.bind action next s ≠ .error (.User (.Error_SError iesb)) t
  cases outcome : action s with
  | ok a u => simpa only [EStateM.bind, outcome] using rest a u outcome iesb t
  | error e u =>
    intro wrong
    apply first iesb t
    simp only [EStateM.bind, outcome] at wrong
    rw [outcome]
    cases wrong
    rfl

theorem avoidsSErrorPureAt {α : Type} (value : α) (s : State) :
    AvoidsSErrorAt (pure value) s := by
  intro b t hh
  cases hh

theorem avoidsSErrorReadAt {α : Type} (reg : RegisterRef Regs α) (s : State) :
    AvoidsSErrorAt (readReg reg : SailM α) s := by
  intro b t hh
  cases hh

theorem avoidsSErrorOfOk {α : Type} {action : SailM α} {s t : State} {value : α}
    (normal : action s = .ok value t) : AvoidsSErrorAt action s := by
  intro iesb after
  rw [normal]
  intro impossible
  cases impossible

theorem avoidsSErrorCatchAt {α : Type} {action : SailM α}
    {handler : exception → SailM α} {s : State}
    (handled : ∀ ex t, action s = .error (.User ex) t → AvoidsSErrorAt (handler ex) t) :
    AvoidsSErrorAt (sailTryCatch action handler) s := by
  intro iesb t
  show PreSail.sailTryCatch action handler s ≠ _
  simp only [PreSail.sailTryCatch, EStateM.tryCatch]
  cases outcome : action s with
  | ok a u => intro wrong; cases wrong
  | error e u =>
    cases e with
    | User ex => exact handled ex u outcome iesb t
    | _ => intro wrong; cases wrong

set_option maxHeartbeats 900000 in
open IsaWitness.Std.Kit.Tools.NoUser in
source_no_user userMid_noSError_source :
    fun (enc : __InstrEnc) (word : BitVec 32) => userMid enc word
    allowing (fun ex => ∀ b, ex ≠ .Error_SError b)

theorem userMid_noSError (enc : __InstrEnc) (word : BitVec 32) (s : State) :
    AvoidsSErrorAt (userMid enc word) s := by
  intro b t outcome
  exact userMid_noSError_source enc word s _ t outcome b rfl

/-- Only actual cycle paths need an SError exclusion for the side-effecting phases. -/
theorem userBody_noSError_of_selected_decode {real : Type} [SailReal real]
    {P I E Selected : State → Prop}
    (ready : LatchedCycleInv P I E Selected)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ t, I t → Selected t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
    (handle : ∀ enc w ex t, I t → (∀ b, ex ≠ .Error_SError b) →
      AvoidsSErrorAt (execHandler enc w ex) t)
    (endReady : ∀ t, E t → CycleEpilogueReady t)
    (t : State) (pt : P t) : AvoidsSErrorAt (userBody (real := real)) t := by
  have hR := ready.toS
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
    refine cycleOutcomeReady_bind (fun _ h => h) (hR.fetchK pc u pu) fun fetched v actual iv => ?_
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
      simpa only [recorded] using decode t7 i7 (hR.selected _ _ _ _ _ p5 h6 h7) encoding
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

theorem userBody_noSError_of_latched_decode {real : Type} [SailReal real] {P I E : State → Prop}
    (ready : CycleInv P I E)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ t, I t → ThisInstrA64 t.regs →
      AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get t.regs)) t)
    (handle : ∀ enc w ex t, I t → (∀ b, ex ≠ .Error_SError b) →
      AvoidsSErrorAt (execHandler enc w ex) t)
    (endReady : ∀ t, E t → CycleEpilogueReady t)
    (t : State) (pt : P t) : AvoidsSErrorAt (userBody (real := real)) t :=
  userBody_noSError_of_selected_decode ready.atLatch fetch (fun t live _ => decode t live) handle
      endReady t pt

/-- Only actual cycle paths need an SError exclusion for the side-effecting phases. -/
theorem userBody_noSError_of_cuts {real : Type} [SailReal real] {P I E : State → Prop}
    (ready : CycleInv P I E)
    (fetch : ∀ t, P t → FetchScope t → fetchWord? t t.regs._PC = none →
      AvoidsSErrorAt (__FetchInstr t.regs._PC : SailM (__InstrEnc × BitVec 32)) t)
    (decode : ∀ w t, I t → AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 w) t)
    (handle : ∀ enc w ex t, I t → (∀ b, ex ≠ .Error_SError b) →
      AvoidsSErrorAt (execHandler enc w ex) t)
    (endReady : ∀ t, E t → CycleEpilogueReady t)
    (t : State) (pt : P t) : AvoidsSErrorAt (userBody (real := real)) t :=
  userBody_noSError_of_latched_decode ready fetch (fun t phase _ => decode _ t phase)
    handle endReady t pt

theorem branchType_ne_reset_bool {r : Regs} (safe : BttNotReset r) :
    (Register.Branchtypetaken.get r == BranchType.BranchType_RESET) = false := by
  unfold BttNotReset at safe
  change Register.Branchtypetaken.get r ≠ BranchType.BranchType_RESET at safe
  revert safe
  cases Register.Branchtypetaken.get r <;> intro safe <;> first | rfl | exact False.elim (safe rfl)

theorem cycleTry_noSError_of_latched_cuts {real : Type} [SailReal real]
    {P I E Selected : State → Prop}
    (ready : LatchedCycleInv P I E Selected)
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

theorem cycleTry_noSError_of_cuts {real : Type} [SailReal real] {P I E : State → Prop}
    (ready : CycleInv P I E)
    (pending : ∀ req s, P s → AvoidsSErrorAt (TakePendingInterrupts req) s)
    (body : ∀ s, P s → AvoidsSErrorAt (userBody (real := real)) s) :
    NoSErrorStep (real := real) P :=
  cycleTry_noSError_of_latched_cuts ready.atLatch pending body

end IsaWitness.Std.UserView
end
