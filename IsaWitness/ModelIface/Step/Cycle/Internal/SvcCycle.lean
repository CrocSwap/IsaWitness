/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
public import IsaWitness.ModelIface.Step.Shims


variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! The SVC word observer at the original Sail cycle and fetch boundaries. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.Exception.SvcDecode

namespace IsaWitness.Std.UserView
set_option autoImplicit false

/-- The request passed by the source cycle checks all six pending interrupt classes. -/
theorem cycleDraws_pending_classes :
    (cycleDraws : SailM InterruptReq) = (do
      let _ ← undefined_bool_at (.site 7639) ()
      let _ ← Halted ()
      let request ← undefined_InterruptReq (.site 7640) ()
      pure (allPendingClasses request)) := by
  rfl

/-- The observer takes the original prefix and fetch, with an absent observation on pending EDESR.
    -/
theorem svcFetchRun_eq :
    svcFetchRun = (do
      let _ ← userPrefixA
      let status ← readReg Register.EDESR
      if !IsZero status then pure none
      else
        let pc ← userFetchAddr
        let fetched ← __FetchInstr pc
        pure (some fetched)) := by
  simp only [svcFetchRun, userPrefixA, userFetchAddr, bind_assoc, pure_bind, ite_bind']

/-- A reported A64 word requires the halted test, interrupt check, and fetch to succeed in sequence.
    -/
theorem cycleA64Word_iff {s : State} {word : BitVec 32} :
    cycleA64Word s = some word ↔
      ∃ request pending checked fetched,
        ReachesPending s pending request ∧
        TakePendingInterrupts (allPendingClasses request) pending = .ok false checked ∧
        svcFetchRun checked = .ok (some (.__A64, word)) fetched := by
  constructor
  · intro h
    unfold cycleA64Word at h
    split at h <;> try contradiction
    rename_i discarded afterChoice hchoice
    split at h <;> try contradiction
    rename_i afterHalt hhalt
    split at h <;> try contradiction
    rename_i request pending hrequest
    split at h <;> try contradiction
    rename_i checked hchecked
    split at h <;> try contradiction
    rename_i fetchedWord fetched hfetch
    injection h with hword
    subst fetchedWord
    exact ⟨request, pending, checked, fetched,
      ⟨discarded, afterChoice, afterHalt, hchoice, hhalt, hrequest⟩, hchecked, hfetch⟩
  · rintro ⟨request, pending, checked, fetched,
      ⟨discarded, afterChoice, afterHalt, hchoice, hhalt, hrequest⟩, hchecked, hfetch⟩
    simp only [cycleA64Word, hchoice, hhalt, hrequest, hchecked, hfetch]

private theorem cycleDraws_of_reachesPending {s pending : State} {request : InterruptReq}
    (h : ReachesPending s pending request) :
    cycleDraws s = .ok (allPendingClasses request) pending := by
  obtain ⟨discarded, afterChoice, afterHalt, hchoice, hhalt, hrequest⟩ := h
  rw [cycleDraws_pending_classes]
  simp [bind, EStateM.bind, hchoice, hhalt, hrequest, pure, EStateM.pure]

private theorem runSome {α : Type} {action : SailM α} {s t : State} {value : α}
    (h : (do let v ← action; pure (some v) : SailM (Option α)) s = .ok (some value) t) :
    action s = .ok value t := by
  rcases hrun : action s with ⟨result, completed⟩ | ⟨error, failed⟩
  · simp [bind, EStateM.bind, hrun, pure, EStateM.pure] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · simp [bind, EStateM.bind, hrun] at h

/-- A successful observation supplies the exact prefix and fetch results of the source split. -/
theorem svcFetchRun_some {s fetchedState : State} {fetched : __InstrEnc × BitVec 32}
    (h : svcFetchRun s = .ok (some fetched) fetchedState) :
    ∃ drawn prefixState,
      userPrefix s = .ok drawn prefixState ∧
      ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prefixState =
        .ok fetched fetchedState := by
  rw [svcFetchRun_eq] at h
  rcases hprefix : userPrefixA s with ⟨drawn, afterPrefix⟩ | ⟨error, failed⟩
  · rcases hread : (readReg Register.EDESR : SailM (BitVec 32)) afterPrefix with
      ⟨status, afterRead⟩ | ⟨error, failed⟩
    · by_cases hdebug : (!IsZero status) = true
      · simp [bind, EStateM.bind, hprefix, hread, hdebug, pure, EStateM.pure] at h
      · have prefixOk : userPrefix s = .ok drawn afterRead := by
          rw [userPrefix_split]
          simp [bind, EStateM.bind, hprefix, hread, hdebug, pure, EStateM.pure]
        refine ⟨drawn, afterRead, prefixOk, ?_⟩
        apply runSome
        simp only [bind_assoc]
        simpa [bind, EStateM.bind, hprefix, hread, hdebug] using h
    · simp [bind, EStateM.bind, hprefix, hread] at h
  · simp [bind, EStateM.bind, hprefix] at h

private theorem bind_at_ok {α β : Type} {action : SailM α} {next : α → SailM β}
    {s t : State} {value : α} (h : action s = .ok value t) :
    (action >>= next) s = next value t := by
  simp only [bind, EStateM.bind, h]

private theorem tryCatch_at_result {α : Type} {x y : SailM α} {s t : State}
    (handler : exception → SailM α) (h : x s = y t) :
    sailTryCatch x handler s = sailTryCatch y handler t := by
  simp only [ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch, h]

private theorem instructionExecute_after_fetch {real : Type} [SailReal real]
    {s prefixState fetchedState : State} {drawn fetched : __InstrEnc × BitVec 32}
    (hprefix : userPrefix s = .ok drawn prefixState)
    (hfetch : ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prefixState =
      .ok fetched fetchedState) :
    (__InstructionExecute (real := real) () : SailM Unit) s =
      (do
        sailTryCatch (do
            userMid fetched.1 fetched.2
            __DecodeExecute (real := real) fetched.1 fetched.2
            PMUEvent PMU_EVENT_INST_RETIRED)
          (execHandler drawn.1 drawn.2)
        userEnd : SailM Unit) fetchedState := by
  have hbody : (do
      let pc ← userFetchAddr
      let word ← __FetchInstr pc
      userMid word.1 word.2
      __DecodeExecute (real := real) word.1 word.2
      PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) prefixState =
      (do
        userMid fetched.1 fetched.2
        __DecodeExecute (real := real) fetched.1 fetched.2
        PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) fetchedState := by
    simpa only [bind_assoc] using bind_at_ok hfetch
      (next := fun word => do
        userMid word.1 word.2
        __DecodeExecute (real := real) word.1 word.2
        PMUEvent PMU_EVENT_INST_RETIRED)
  rw [userStep real]
  rw [bind_at_ok hprefix]
  have hcatch := tryCatch_at_result (execHandler drawn.1 drawn.2) hbody
  simp only [bind, EStateM.bind] at hcatch ⊢
  rw [hcatch]

private theorem topLevel_at_instruction {real : Type} [SailReal real]
    {s pending checked : State} {request : InterruptReq}
    (hoff : Debug.Off s) (hdraw : cycleDraws s = .ok request pending)
    (hpending : TakePendingInterrupts request pending = .ok false checked)
    (hnotReset : BttNotReset checked.regs) :
    (__TopLevel (real := real) () : SailM Unit) s =
      sailTryCatch (__InstructionExecute (real := real) ()) topHandler checked := by
  have hbtt : (checked.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    unfold BttNotReset at hnotReset
    generalize checked.regs.Branchtypetaken = branch at hnotReset ⊢
    cases branch <;> first | rfl | exact False.elim (hnotReset rfl)
  rw [cycleSplit real s hoff, bind_at_ok hdraw]
  apply tryCatch_at_result
  simp [bind, EStateM.bind, hpending, readReg, PreSail.readReg_apply, hbtt]

/-- A word returned by the cycle observer is the A64 word at Sail's fetch boundary.
The final equation resumes both original handlers and instruction execution from that fetch state.
    -/
theorem topLevel_of_cycleA64Word {real : Type} [SailReal real] {s : State} {word : BitVec 32}
    (hoff : Debug.Off s) (h : cycleA64Word s = some word) :
    ∃ request pending checked drawn prefixState fetchedState,
      cycleDraws s = .ok request pending ∧
      TakePendingInterrupts request pending = .ok false checked ∧
      userPrefix checked = .ok drawn prefixState ∧
      ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prefixState =
        .ok (.__A64, word) fetchedState ∧
      (BttNotReset checked.regs →
        (__TopLevel (real := real) () : SailM Unit) s =
          sailTryCatch (do
              sailTryCatch (do
                  userMid .__A64 word
                  __DecodeExecute (real := real) .__A64 word
                  PMUEvent PMU_EVENT_INST_RETIRED)
                (execHandler drawn.1 drawn.2)
              userEnd)
            topHandler fetchedState) := by
  obtain ⟨request, pending, checked, fetchedState, hreach, hpending, hfetch⟩ :=
    cycleA64Word_iff.mp h
  obtain ⟨drawn, prefixState, hprefix, hword⟩ := svcFetchRun_some hfetch
  have hdraw := cycleDraws_of_reachesPending hreach
  refine ⟨allPendingClasses request, pending, checked, drawn, prefixState, fetchedState,
    hdraw, hpending, hprefix, hword, ?_⟩
  intro hnotReset
  rw [topLevel_at_instruction hoff hdraw hpending hnotReset]
  exact tryCatch_at_result topHandler (instructionExecute_after_fetch hprefix hword)


end IsaWitness.Std.UserView
