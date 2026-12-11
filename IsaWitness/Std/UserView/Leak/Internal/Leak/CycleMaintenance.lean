/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
public import IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMaintenanceFetchFrames
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMaintenanceFetchDesc
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.Model.Closure.Events
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.UserView.Cycle.Internal.CycleBttCuts
import all IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePending
import all IsaWitness.Std.UserView.Cycle.Internal.CycleProof
import IsaWitness.Std.Kit.Tools.ProjectionFrame

/-! Empty maintenance traces on reached A64 cycles at the actual fetch boundary. -/

public section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Exception.SvcDecode
open IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 40000

local macro "maint_step" : tactic =>
  `(tactic| repeat' first
    | assumption
    | events_heads closure
    | ev_known IsaWitness.Std.Leak.MaintenanceAuto
    | (ev_head ArmFull.writeReg; exact mt_writeReg _ _)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact mt_writeReg _ _)
    | ev_unfold_head
    | exact mt_writeReg _ _
    | events_prims closure)

theorem cycleDraws_maint : MaintFreeRun (cycleDraws : SailM InterruptReq) := by
  unfold cycleDraws
  maint_step

theorem userPrefixCore_maint : MaintFreeRun (userPrefixCore : SailM (__InstrEnc × BitVec 32)) := by
  unfold userPrefixCore
  maint_step

theorem userFetchAddr_maint : MaintFreeRun (userFetchAddr : SailM (BitVec 64)) := by
  unfold userFetchAddr
  maint_step

theorem userMid_maint (encoding : __InstrEnc) (word : BitVec 32) :
    MaintFreeRun (userMid encoding word : SailM Unit) := by
  unfold userMid
  maint_step

theorem userEnd_maint : MaintFreeRun (userEnd : SailM Unit) := by
  unfold userEnd
  maint_step

theorem topHandler_maint (fault : exception) : MaintFreeRun (topHandler fault : SailM Unit) := by
  cases fault <;> unfold topHandler <;> maint_step

theorem execHandler_maint (encoding : __InstrEnc) (word : BitVec 32) (fault : exception) :
    MaintFreeRun (execHandler encoding word fault : SailM Unit) := by
  unfold execHandler
  maint_step

def MaintFreeAt {α : Type} (action : SailM α) (s : State) : Prop :=
  ∃ delta, (resultState (action s)).events.toList = s.events.toList ++ delta ∧
    maintTrace delta = []

theorem MaintFreeRun.atState {α : Type} {action : SailM α} (h : MaintFreeRun action) (s : State) :
    MaintFreeAt action s := by
  unfold MaintFreeRun at h
  exact h s

theorem MaintFreeAt.atResult {α : Type} {action : SailM α} {s t : State} {value : α}
    (h : MaintFreeAt action s) (ran : action s = .ok value t) : maintTrace (eventDelta s t) = [] := by
  obtain ⟨delta, appended, empty⟩ := h
  rw [ran] at appended
  change t.events.toList = s.events.toList ++ delta at appended
  rw [eventDelta_of_append appended, empty]

theorem MaintFreeAt.of_result_eq {α : Type} {action reference : SailM α} {s : State}
    (eq : action s = reference s) (h : MaintFreeAt reference s) : MaintFreeAt action s := by
  unfold MaintFreeAt at *
  rw [eq]
  exact h

theorem MaintFreeAt.bind {α β : Type} {a : SailM α} {k : α → SailM β} {s : State}
    (first : MaintFreeAt a s) (later : ∀ v t, a s = .ok v t → MaintFreeAt (k v) t) :
    MaintFreeAt (a >>= k) s := by
  rcases first with ⟨beforeEvents, before, beforeFree⟩
  unfold MaintFreeAt
  simp only [Bind.bind, EStateM.bind]
  cases ran : a s with
  | error reason t =>
    rw [ran] at before
    exact ⟨beforeEvents, before, beforeFree⟩
  | ok value t =>
    obtain ⟨afterEvents, after, afterFree⟩ := later value t ran
    rw [ran] at before
    change t.events.toList = s.events.toList ++ beforeEvents at before
    refine ⟨beforeEvents ++ afterEvents, ?_, ?_⟩
    · change (resultState (k value t)).events.toList = _
      rw [after, before, List.append_assoc]
    · rw [maintTrace_append, beforeFree, afterFree]
      rfl

theorem MaintFreeAt.tryCatch {α : Type} {a : SailM α} {k : exception → SailM α} {s : State}
    (first : MaintFreeAt a s) (later : ∀ e t, a s = .error (.User e) t → MaintFreeAt (k e) t) :
    MaintFreeAt (ArmFull.sailTryCatch a k) s := by
  rcases first with ⟨beforeEvents, before, beforeFree⟩
  unfold MaintFreeAt
  simp only [ArmFull.sailTryCatch, PreSail.sailTryCatch, EStateM.tryCatch]
  cases ran : a s with
  | ok value t =>
    rw [ran] at before
    exact ⟨beforeEvents, before, beforeFree⟩
  | error reason t =>
    rw [ran] at before
    cases reason with
    | User e =>
      obtain ⟨afterEvents, after, afterFree⟩ := later e t ran
      change t.events.toList = s.events.toList ++ beforeEvents at before
      refine ⟨beforeEvents ++ afterEvents, ?_, ?_⟩
      · change (resultState (k e t)).events.toList = _
        rw [after, before, List.append_assoc]
      · rw [maintTrace_append, beforeFree, afterFree]
        rfl
    | _ => exact ⟨beforeEvents, before, beforeFree⟩

private theorem svcFetchRun_cycleFetch (s : State) (h : EdesrZero s.regs) :
    SvcDecode.svcFetchRun s = (do
      let _ ← userPrefix
      let pc ← userFetchAddr
      let fetched ← __FetchInstr pc
      pure (some fetched) : SailM (Option (__InstrEnc × BitVec 32))) s := by
  rw [svcFetchRun_eq]
  simp only [Bind.bind, EStateM.bind, userPrefix_eq_core s h, userPrefixCore_before_debug, pure, EStateM.pure]
  have frame := userPrefixA_edesr s
  cases ran : userPrefixA s with
  | ok result t =>
    have status : t.regs.bank_BitVec_32 Bank_BitVec_32.EDESR = 0#32 := by
      simp only [ran, Kit.Core.ObservationFrame.stateOf, edesrP] at frame
      exact frame.trans h
    simp [readReg, PreSail.readReg_apply, status, IsZero, EStateM.pure, EStateM.bind]
  | error fault t => rfl

private theorem actualCyclePending {s pending : State} {request : InterruptReq}
    (off : Debug.Off s) (ran : cycleDraws s = .ok request pending) :
    ∃ raw, ReachesPending s pending raw ∧ request = allPendingClasses raw := by
  rw [cycleDraws_pending_classes] at ran
  simp only [Bind.bind, EStateM.bind] at ran
  cases drew : (undefined_bool_at (.site 7639) () : SailM Bool) s with
  | error error stopped => simp [drew] at ran
  | ok discarded afterChoice =>
    have haltFalse : Halted () afterChoice = .ok false afterChoice := by
      have registers : afterChoice.regs = s.regs := undefined_bool_at_regs drew
      rw [halted_run, registers, haltedAt_of_off off]
    cases requestRun : (undefined_InterruptReq (.site 7640) () : SailM InterruptReq) afterChoice with
    | error error stopped => simp [drew, haltFalse, requestRun] at ran
    | ok raw afterRequest =>
      simp [drew, haltFalse, requestRun, pure, EStateM.pure] at ran
      rcases ran with ⟨rfl, rfl⟩
      exact ⟨raw, ⟨discarded, afterChoice, afterChoice, drew, haltFalse, requestRun⟩, rfl⟩

private theorem actualCycleWord {s pending checked fetched : State} {request : InterruptReq} {word : BitVec 32}
    (off : Debug.Off s) (draws : cycleDraws s = .ok request pending)
    (poll : TakePendingInterrupts request pending = .ok false checked)
    (fetchedWord : svcFetchRun checked = .ok (some (.__A64, word)) fetched) :
    cycleA64Word s = some word := by
  obtain ⟨raw, path, rfl⟩ := actualCyclePending off draws
  exact cycleA64Word_iff.mpr ⟨raw, pending, checked, fetched, path, poll, fetchedWord⟩

source_success_projection_frame pref_mode :
  (userPrefixCore : SailM (__InstrEnc × BitVec 32)) using fetchMode

private theorem fetchedA64_of_mode {s t : State} {pc : BitVec 64} {enc : __InstrEnc} {word : BitVec 32}
    (a64 : s.regs.PSTATE.nRW = 0#1)
    (ran : (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (enc, word) t) :
    enc = .__A64 := by
  unfold __FetchInstr at ran
  simp only [undefined_bitvector_at, PreSail.undefined_bitvector_at, undefined_bool_at,
    PreSail.undefined_bool_at, undefined___InstrEnc, internal_pick_at, PreSail.internal_pick_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    Bind.bind, EStateM.bind] at ran
  rcases made : CreateAccDescIFetch () s with ⟨d, created⟩ | ⟨error, failed⟩
  · have declaredMode := desc_mode s d created made
    let adjusted : State := {created with regs := Register.BTypeCompatible.set false created.regs}
    have adjust : SetBTypeCompatible false created = .ok () adjusted := rfl
    simp only [made, adjust] at ran
    rcases checked : CheckSoftwareStep () adjusted with ⟨value, prepared⟩ | ⟨error, failed⟩
    · have known : prepared.regs.PSTATE.nRW = 0#1 :=
        (step_mode adjusted value prepared checked).trans (declaredMode.trans a64)
      have read : (readReg Register.PSTATE : SailM ProcState) prepared = .ok prepared.regs.PSTATE prepared := rfl
      simp only [checked, read, known, beq_self_eq_true, ite_true] at ran
      obtain ⟨_, aligned, _, ran⟩ := IsaWitness.Std.Exception.bind_ok
        (x := AArch64_CheckPCAlignment ()) ran
      obtain ⟨address, havePC, _, ran⟩ := IsaWitness.Std.Exception.bind_ok (x := PC_read ()) ran
      obtain ⟨actualWord, readState, _, ran⟩ := IsaWitness.Std.Exception.bind_ok
        (x := AArch64_MemSingle_read address 4 d true) ran
      obtain ⟨_, endState, _, ran⟩ := IsaWitness.Std.Exception.bind_ok
        (x := AArch64_CheckIllegalState ()) ran
      change EStateM.Result.ok (.__A64, actualWord) endState = .ok (enc, word) t at ran
      exact congrArg Prod.fst (EStateM.Result.ok.inj ran).1.symm
    · simp [checked] at ran
  · simp [made] at ran

private theorem combinedFetchA64 {s t : State} {enc : __InstrEnc} {word : BitVec 32}
    (zero : EdesrZero s.regs) (a64 : s.regs.PSTATE.nRW = 0#1)
    (ran : (do
      let _ ← userPrefix
      let pc ← userFetchAddr
      __FetchInstr pc : SailM (__InstrEnc × BitVec 32)) s = .ok (enc, word) t) :
    enc = .__A64 := by
  obtain ⟨drawn, prefixState, prefixRun, rest⟩ := IsaWitness.Std.Exception.bind_ok ran
  have prefixMode : prefixState.regs.PSTATE.nRW = 0#1 := by
    rw [userPrefix_eq_core s zero] at prefixRun
    exact (pref_mode s drawn prefixState prefixRun).trans a64
  obtain ⟨pc, addressState, addressRun, fetched⟩ := IsaWitness.Std.Exception.bind_ok rest
  rw [userFetchAddr_run prefixState prefixMode] at addressRun
  rcases EStateM.Result.ok.inj addressRun with ⟨rfl, rfl⟩
  exact fetchedA64_of_mode (s := {prefixState with regs :=
    {prefixState.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true}}) prefixMode fetched

private theorem userStep_maint {real : Type} [SailReal real] {s : State}
    (zero : EdesrZero s.regs) (a64 : s.regs.PSTATE.nRW = 0#1)
    (decode : ∀ w t, svcFetchRun s = .ok (some (.__A64, w)) t →
      MaintFreeRun (__DecodeExecute (real := real) .__A64 w : SailM Unit)) :
    MaintFreeAt (__InstructionExecute (real := real) ()) s := by
  rw [userStep real]
  apply MaintFreeAt.bind
  · exact MaintFreeAt.of_result_eq (userPrefix_eq_core s zero) (userPrefixCore_maint.atState s)
  intro drawn prefixed prefixRun
  apply MaintFreeAt.bind
  · apply MaintFreeAt.tryCatch
    · apply MaintFreeAt.bind (userFetchAddr_maint.atState prefixed)
      intro pc addressed addrRun
      apply MaintFreeAt.bind ((IsaWitness.Std.Leak.MaintenanceAuto.ArmFull.Functions.__FetchInstr pc).atState addressed)
      intro fetched finished fetchRun
      rcases fetched with ⟨encoding, word⟩
      have complete : (do
        let _ ← userPrefix
        let address ← userFetchAddr
        __FetchInstr address : SailM (__InstrEnc × BitVec 32)) s = .ok (encoding, word) finished := by
        simp only [Bind.bind, EStateM.bind, prefixRun, addrRun, fetchRun]
      have exactEncoding := combinedFetchA64 zero a64 complete
      subst encoding
      have detector : svcFetchRun s = .ok (some (.__A64, word)) finished := by
        rw [svcFetchRun_cycleFetch s zero]
        have withSome : (do
          let fetched ← (do
            let _ ← userPrefix
            let address ← userFetchAddr
            __FetchInstr address : SailM (__InstrEnc × BitVec 32))
          pure (some fetched) : SailM (Option (__InstrEnc × BitVec 32))) s =
            .ok (some (.__A64, word)) finished := by
          simp only [Bind.bind, EStateM.bind, prefixRun, addrRun, fetchRun, pure, EStateM.pure]
        simpa only [bind_assoc] using withSome
      apply MaintFreeAt.bind ((userMid_maint .__A64 word).atState finished)
      intro _ ready _
      apply MaintFreeAt.bind ((decode word finished detector).atState ready)
      intro _ retired _
      exact (IsaWitness.Std.Leak.MaintenanceAuto.ArmFull.Functions.PMUEvent PMU_EVENT_INST_RETIRED).atState retired
    · intro e err _
      exact (execHandler_maint drawn.1 drawn.2 e).atState err
  · intro _ epilogue _
    exact userEnd_maint.atState epilogue

theorem topMaint_of_admittedWords {real : Type} [SailReal real] {s : State}
    (off : Debug.Off s) (zero : EdesrZero s.regs) (btt : BttNotReset s.regs)
    (a64 : s.regs.PSTATE.nRW = 0#1)
    (decode : ∀ w, cycleA64Word s = some w →
      MaintFreeRun (__DecodeExecute (real := real) .__A64 w : SailM Unit)) :
    MaintFreeAt (__TopLevel (real := real) ()) s := by
  apply MaintFreeAt.of_result_eq (cycleSplit real s off)
  apply MaintFreeAt.bind (cycleDraws_maint.atState s)
  intro request drawn drawRun
  apply MaintFreeAt.tryCatch
  · apply MaintFreeAt.bind ((IsaWitness.Std.Leak.MaintenanceAuto.ArmFull.Functions.TakePendingInterrupts request).atState drawn)
    intro taken checked poll
    cases taken
    · have same := takePending_false_same (cycleDraws_state drawRun ▸ a64) poll
      have keeps : checked.regs = s.regs := same.1.trans (congrArg (fun state : State => state.regs) (cycleDraws_state drawRun))
      have noReset : (Register.Branchtypetaken.get checked.regs == BranchType.BranchType_RESET) = false := by
        change (checked.regs.Branchtypetaken == BranchType.BranchType_RESET) = false
        rw [keeps]
        unfold BttNotReset at btt
        generalize s.regs.Branchtypetaken = b at btt ⊢
        cases b <;> first | rfl | exact False.elim (btt rfl)
      refine MaintFreeAt.of_result_eq ?_ (userStep_maint (keeps.symm ▸ zero) (keeps.symm ▸ a64) ?_)
      · simp only [Bool.not_false, ite_true, bind, EStateM.bind, PreSail.readReg_apply, readReg,
          noReset, Bool.false_eq_true, ite_false, pure]
      · intro word endpoint found
        exact decode word (actualCycleWord off drawRun poll found)
    · exact (mt_pure ()).atState checked
  · intro e err _
    exact (topHandler_maint e).atState err

theorem topMaint_withoutWord {real : Type} [SailReal real] {s t : State}
    (off : Debug.Off s) (zero : EdesrZero s.regs) (btt : BttNotReset s.regs)
    (a64 : s.regs.PSTATE.nRW = 0#1)
    (noWord : cycleA64Word s = none)
    (ran : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    maintTrace (eventDelta s t) = [] := by
  apply MaintFreeAt.atResult ?_ ran
  apply topMaint_of_admittedWords off zero btt a64
  intro w h
  rw [noWord] at h
  cases h


end IsaWitness.Std.Leak
end
