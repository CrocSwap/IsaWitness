/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CycleProof
public import IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
public import IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.UserView.Cycle.Internal.CycleBtt
import all IsaWitness.Std.UserView.Cycle.Internal.CycleBttCuts
import all IsaWitness.Std.Arch.Exception.Internal.SvcDecode
import all IsaWitness.Std.Base.Readiness.Cycle
public import IsaWitness.Std.UserView.Cycle.Internal.CycleTopCatch
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePending
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePollObserved
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePollReturn
public import IsaWitness.Std.UserView.Fetch.Internal.FetchEncoding
public import IsaWitness.Std.Kit.Tools.ProjectionFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogueLevel
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME

public section
namespace IsaWitness.Std.UserView

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Std.Exception.Drive (Same)

set_option autoImplicit false
set_option maxRecDepth 16000

/-- The top-level catch ends an interrupt cycle on the exact taken entry
state. Instruction fetch and the instruction epilogue do not run. -/
theorem topLevel_eq_interruptEntry {real : Type} [SailReal real] {s pending entered : State}
    {request : InterruptReq} (off : Debug.Off s)
    (drawn : cycleDraws s = .ok request pending)
    (taken : TakePendingInterrupts request pending = .error (.User (.Error_ExceptionTaken ())) entered) :
    (__TopLevel (real := real) () : SailM Unit) s = .ok () entered := by
  rw [cycleSplit real s off]
  simp only [bind, EStateM.bind, drawn, ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch,
    taken, topHandler]
  rfl


private theorem prefixA_edesr {s t : State} {drawn : __InstrEnc × BitVec 32}
    (actual : userPrefixA s = .ok drawn t) :
    Register.EDESR.get t.regs = Register.EDESR.get s.regs := by
  simp only [userPrefixA, bind, EStateM.bind, undefined___InstrEnc, internal_pick_at,
    PreSail.internal_pick_at, PreSail.chooseAt, undefined_bitvector_at,
    PreSail.undefined_bitvector_at, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    Exception.edscr_read_run, EDSCR_write, PreSail.readReg_apply, PreSail.writeReg_apply,
    EStateM.Result.ok.injEq] at actual
  rw [← actual.2]
  rfl

/-- A nonzero EDESR causes the observer to omit the word, independently
of what the original pending debug checks would do. -/
theorem svcFetchRun_noWord_of_edesr {s : State} {fetched : __InstrEnc × BitVec 32} {t : State}
    (nonzero : Register.EDESR.get s.regs ≠ 0#32) :
    svcFetchRun s ≠ .ok (some fetched) t := by
  intro actual
  rw [svcFetchRun_eq] at actual
  cases pre : userPrefixA s with
  | error e q =>
    simp only [bind, EStateM.bind, pre] at actual
    cases actual
  | ok drawn q =>
    have status : (!IsZero (Register.EDESR.get q.regs)) = true := by
      rw [prefixA_edesr pre]
      simpa [IsZero] using nonzero
    have read : (readReg Register.EDESR : SailM (BitVec 32)) q =
        .ok (Register.EDESR.get q.regs) q := rfl
    simp only [bind, EStateM.bind, pre, read, status, ite_true, pure, EStateM.pure,
      EStateM.Result.ok.injEq, reduceCtorEq, false_and] at actual

/-- The diagnostic observer sees the same word as the original
instruction fetch after a successful guarded prefix. -/
theorem svcFetchRun_of_actual {s prefetched fetched : State} {drawn : __InstrEnc × BitVec 32}
    {word : BitVec 32} (zero : EdesrZero s.regs) (pre : userPrefix s = .ok drawn prefetched)
    (actual : ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prefetched =
      .ok (.__A64, word) fetched) :
    svcFetchRun s = .ok (some (.__A64, word)) fetched := by
  rw [userPrefix_eq_core s zero, userPrefixCore_before_debug] at pre
  cases atPrefix : userPrefixA s with
  | error e q => simp [bind, EStateM.bind, atPrefix] at pre
  | ok picked q =>
    simp only [bind, EStateM.bind, atPrefix, PreSail.readReg_apply, pure, EStateM.pure,
      EStateM.Result.ok.injEq] at pre
    obtain ⟨rfl, rfl⟩ := pre
    have status : (!IsZero (Register.EDESR.get q.regs)) = false := by
      rw [prefixA_edesr atPrefix, zero]
      rfl
    have read : (readReg Register.EDESR : SailM (BitVec 32)) q =
        .ok (Register.EDESR.get q.regs) q := rfl
    rw [svcFetchRun_eq]
    simp only [bind, EStateM.bind, atPrefix, read, status, Bool.false_eq_true, ite_false,
      pure, EStateM.pure]
    cases address : userFetchAddr q with
    | error problem state =>
      simp only [bind, EStateM.bind, address] at actual
      cases actual
    | ok pc state =>
      simp only [bind, EStateM.bind, address] at actual
      simp only [actual]

/-- A given request from the original cycle draws can be read on the
same non-halted path by the fetch observer. -/
theorem reachesPending_of_cycleDraws {s pending : State} {request : InterruptReq}
    (off : Debug.Off s) (draws : cycleDraws s = .ok request pending) :
    ∃ original, ReachesPending s pending original ∧ allPendingClasses original = request := by
  rw [cycleDraws_pending_classes] at draws
  obtain ⟨discarded, afterChoice, choice, remainder⟩ := bind_ok draws
  have same := undefined_bool_at_regs choice
  have running : Halted () afterChoice = .ok false afterChoice := by
    rw [halted_run, same, haltedAt_of_off off]
  have tail : (do
    let request ← undefined_InterruptReq (.site 7640) ()
    pure (allPendingClasses request) : SailM InterruptReq) afterChoice =
      .ok request pending := by
    simpa only [bind, EStateM.bind, running] using remainder
  obtain ⟨original, sourcePending, actual, ret⟩ := bind_ok tail
  have returned : EStateM.Result.ok (allPendingClasses original) sourcePending = .ok request pending := ret
  obtain ⟨eqRequest, sameState⟩ := EStateM.Result.ok.inj returned
  subst sourcePending
  exact ⟨original, ⟨discarded, afterChoice, afterChoice, choice, running, actual⟩, eqRequest⟩


/-- The original top-level executes the instruction body at the checked
poll state when the observed branch type rules out reset catch. -/
theorem topLevel_eq_checkedInstruction {real : Type} [SailReal real]
    {s pending checked : State} {request : InterruptReq}
    (off : Debug.Off s) (drawn : cycleDraws s = .ok request pending)
    (polled : TakePendingInterrupts request pending = .ok false checked)
    (notReset : BttNotReset checked.regs) :
    (__TopLevel (real := real) () : SailM Unit) s =
      sailTryCatch (__InstructionExecute (real := real) ()) topHandler checked := by
  have branch : (checked.regs.Branchtypetaken == BranchType.BranchType_RESET) = false := by
    unfold BttNotReset at notReset
    generalize checked.regs.Branchtypetaken = value at notReset ⊢
    cases value <;> first | rfl | exact False.elim (notReset rfl)
  rw [cycleSplit real s off]
  simp [bind, EStateM.bind, drawn, polled, branch, readReg, PreSail.readReg_apply,
    ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch]

/-- The instruction handler resumes only its epilogue after an actual
fetch abort that completed architectural exception entry. -/
theorem checkedInstruction_of_fetchException {real : Type} [SailReal real]
    {checked prepared entered : State} {drawn : __InstrEnc × BitVec 32}
    (pre : userPrefix checked = .ok drawn prepared)
    (fetch : ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prepared =
      .error (.User (.Error_ExceptionTaken ())) entered) :
    (__InstructionExecute (real := real) () : SailM Unit) checked = userEnd entered := by
  obtain ⟨pc, atFetch, address⟩ := userFetchAddr_ok prepared
  have fetchResult : __FetchInstr pc atFetch = .error (.User (.Error_ExceptionTaken ())) entered := by
    simpa only [bind, EStateM.bind, address] using fetch
  rw [userStep real]
  simp only [bind, EStateM.bind, pre, ArmFull.sailTryCatch, PreSail.sailTryCatch,
    EStateM.tryCatch, address, fetchResult, execHandler]
  rfl


private theorem debugOff_of_same {s t : State} (same : Same s t)
    (off : Debug.Off s) : Debug.Off t := by
  obtain ⟨word, reads, hde, tda, status⟩ := off.noHalt.edscr
  refine ⟨?_, ⟨⟨word, answers_of_same same reads, hde, tda, status⟩,
    answers_of_same same off.noHalt.edeccr, ?_⟩, answers_of_same same off.speOff, ?_, ?_⟩
  · simpa only [same.1] using off.mdscr
  · simpa only [same.1] using off.noHalt.edecr
  · simpa only [same.1] using off.speIdle
  · simpa only [same.1] using answers_of_same same off.brbeOff

private theorem cycle_pollError_of_live {real : Type} [SailReal real]
    {s pending interrupted final : State} {req : InterruptReq} {err : Sail.Error exception}
    (off : Debug.Off s) (draws : cycleDraws s = .ok req pending)
    (polled : TakePendingInterrupts req pending = .error err interrupted)
    (live : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    err = .User (.Error_ExceptionTaken ()) ∧ interrupted = final := by
  rw [cycleSplit real s off] at live
  simp only [bind, EStateM.bind, draws] at live
  rcases topCatch_ok_result live with ran | taken
  · simp only [EStateM.bind, polled] at ran
    cases ran
  · simp only [EStateM.bind, polled] at taken
    exact EStateM.Result.error.inj taken

private theorem checkedInstruction_of_fetchError {real : Type} [SailReal real]
    {checked prepared failed : State} {drawn : __InstrEnc × BitVec 32} {err : Sail.Error exception}
    (pre : userPrefix checked = .ok drawn prepared)
    (actual : ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prepared =
      .error err failed) :
    (__InstructionExecute (real := real) () : SailM Unit) checked =
      (sailTryCatch (EStateM.throw err : SailM Unit) (execHandler drawn.1 drawn.2) >>=
        fun _ => userEnd) failed := by
  obtain ⟨pc, atFetch, address⟩ := userFetchAddr_ok prepared
  have seen : __FetchInstr pc atFetch = .error err failed := by
    simpa only [bind, EStateM.bind, address] using actual
  rw [userStep real]
  simp only [bind, EStateM.bind, pre, ArmFull.sailTryCatch, PreSail.sailTryCatch,
    EStateM.tryCatch, address, seen, EStateM.throw]

private theorem checkedInstruction_of_fetchRaw {real : Type} [SailReal real]
    {checked prepared failed : State} {drawn : __InstrEnc × BitVec 32} {err : Sail.Error exception}
    (pre : userPrefix checked = .ok drawn prepared)
    (actual : ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prepared =
      .error err failed)
    (unhandled : ∀ e, err ≠ .User e) :
    (__InstructionExecute (real := real) () : SailM Unit) checked = .error err failed := by
  rw [checkedInstruction_of_fetchError (real := real) pre actual]
  cases err with
  | User e => exact False.elim (unhandled e rfl)
  | _ => rfl

private theorem checkedInstruction_of_fetchSError {real : Type} [SailReal real]
    {checked prepared failed : State} {drawn : __InstrEnc × BitVec 32} {iesb : Bool}
    (pre : userPrefix checked = .ok drawn prepared)
    (actual : ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prepared =
      .error (.User (.Error_SError iesb)) failed) :
    (__InstructionExecute (real := real) () : SailM Unit) checked =
      .error (.User (.Error_SError iesb)) failed := by
  rw [checkedInstruction_of_fetchError (real := real) pre actual]
  rfl


source_success_projection_frame prefixCoreWidth : userPrefixCore using (fun s : State => s.regs.PSTATE.nRW)

/-- The original cycle's actual exit requires a fetched word once fetch's
architectural errors are classified. Raw model errors do not complete a cycle. -/
theorem cycleA64Word_of_live_with_fetchErrors {real : Type} [SailReal real]
    {start final : State} (off : Debug.Off start) (width : start.regs.PSTATE.nRW = 0#1)
    (zero : EdesrZero start.regs) (notReset : BttNotReset start.regs)
    (noTx : featureAt start.regs .FEAT_TME = false ∨ start.regs.TSTATE.depth = 0)
    (classify : ∀ req checked drawn prepared err stopped,
      TakePendingInterrupts req start = .ok false checked →
      userPrefix checked = .ok drawn prepared →
      ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prepared =
        .error (.User err) stopped →
      (err = .Error_ExceptionTaken () ∧ stopped.regs.PSTATE.EL ≠ EL0) ∨
        (∃ iesb, err = .Error_SError iesb))
    (live : (__TopLevel (real := real) () : SailM Unit) start = .ok () final)
    (userFinal : final.regs.PSTATE.EL = EL0) :
    ∃ word, cycleA64Word start = some word := by
  obtain ⟨request, pending, draws⟩ := cycleDraws_ok start off
  have pendingEq := cycleDraws_state draws
  subst pending
  cases polled : TakePendingInterrupts request start with
  | error problem interrupted =>
    obtain ⟨rfl, rfl⟩ := cycle_pollError_of_live off draws polled live
    exact False.elim (takePending_userError_elevated width off noTx polled userFinal)
  | ok take checked =>
    cases take
    · have same := takePending_false_same width polled
      have offChecked := debugOff_of_same same off
      have zeroChecked : EdesrZero checked.regs := same.1.symm ▸ zero
      have notResetChecked : BttNotReset checked.regs := same.1.symm ▸ notReset
      obtain ⟨drawn, prepared, preparedRun⟩ := userPrefix_ok checked offChecked zeroChecked
      cases decoded : ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) prepared with
      | ok encoded fetched =>
        obtain ⟨enc, word⟩ := encoded
        have originalPrefix := preparedRun
        rw [userPrefix_eq_core checked zeroChecked] at originalPrefix
        have checkedA64 : checked.regs.PSTATE.nRW = 0#1 := by rw [same.1]; exact width
        have preparedA64 : prepared.regs.PSTATE.nRW = 0#1 :=
          (prefixCoreWidth checked drawn prepared originalPrefix).trans checkedA64
        have address := userFetchAddr_run prepared preparedA64
        have actualFetch : (__FetchInstr prepared.regs._PC : SailM (__InstrEnc × BitVec 32))
            {prepared with regs := {prepared.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true}} =
          .ok (enc, word) fetched := by
          simpa only [IsaWitness.Std.Regime.bind_okS address] using decoded
        let atFetch : State :=
          {prepared with regs := {prepared.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true}}
        have atFetchA64 : atFetch.regs.PSTATE.nRW = 0#1 := preparedA64
        have exactWidth := fetchInstr_encoding_of_success atFetchA64 actualFetch
        subst enc
        obtain ⟨original, pendingSource, rfl⟩ := reachesPending_of_cycleDraws off draws
        exact ⟨word, cycleA64Word_iff.mpr ⟨original, start, checked, fetched, pendingSource, polled,
          svcFetchRun_of_actual zeroChecked preparedRun decoded⟩⟩
      | error problem stopped =>
        rw [topLevel_eq_checkedInstruction (real := real) off draws polled notResetChecked] at live
        have completed := topCatch_ok_result live
        by_cases user : ∃ err, problem = .User err
        · obtain ⟨err, rfl⟩ := user
          rcases classify request checked drawn prepared err stopped polled preparedRun decoded with
            ⟨rfl, higher⟩ | ⟨iesb, rfl⟩
          · have instruction := checkedInstruction_of_fetchException (real := real) preparedRun decoded
            have preserved := userEnd_preservesEL stopped
            rcases completed with ended | ended <;>
              rw [instruction] at ended <;> rw [ended] at preserved <;>
              exact False.elim (higher (preserved.symm.trans userFinal))
          · rw [checkedInstruction_of_fetchSError (real := real) preparedRun decoded] at completed
            rcases completed with impossible | impossible <;> cases impossible
        · have unhandled : ∀ err, problem ≠ .User err := fun err equal => user ⟨err, equal⟩
          rw [checkedInstruction_of_fetchRaw (real := real) preparedRun decoded unhandled] at completed
          rcases completed with impossible | impossible
          · cases impossible
          · exact False.elim (unhandled _ (EStateM.Result.error.inj impossible).1)
    · exact False.elim (takePending_not_true width polled)


end IsaWitness.Std.UserView
end
