/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Fetch.Internal.FetchInstructionRead
public import IsaWitness.Std.UserView.Fetch.Internal.FetchSynchronousChecks
public import IsaWitness.Std.UserView.Fetch.Internal.FetchAlignmentFrame
public import IsaWitness.Std.UserView.Fetch.Internal.FetchStepFrame
public import IsaWitness.Std.Arch.Fetch.FetchControl
import all IsaWitness.Std.Arch.Fetch.FetchControl
public import IsaWitness.Std.UserView.Fetch.Internal.FetchEncoding
import all IsaWitness.Std.UserView.Fetch.Internal.FetchReadGuards
import all IsaWitness.Std.UserView.Fetch.Internal.FetchOutcome
import all IsaWitness.Std.UserView.Fetch.Internal.FetchSynchronousChecks
import all IsaWitness.Std.Arch.Exception.Internal.EntryInterruptLevel

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheWalk
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

source_no_user fetchDescriptor_noUser_for_outcome : CreateAccDescIFetch ()
source_success_projection_frame fetchGuard_illegal : AArch64_CheckIllegalState () using fetchGuards

private theorem descriptor_is_fetch (s : State) :
    FetchOutcome s (CreateAccDescIFetch ())
      (fun d => d.acctype = .AccessType_IFETCH ∧ d.tagchecked = false ∧ d.transactional = false) := by
  have descriptor : OkAll (CreateAccDescIFetch ()) (fun d =>
      d.acctype = .AccessType_IFETCH ∧ d.tagchecked = false ∧ d.transactional = false) := by
    unfold CreateAccDescIFetch NewAccDesc
    repeat (refine OkAll.bind (fun _ => ?_))
    exact OkAll.pure ⟨rfl, rfl, rfl⟩
  cases actual : CreateAccDescIFetch () s with
  | ok acc t =>
    simp only [FetchOutcome, actual]
    have frame := createIFetch_frame () s acc t actual
    exact ⟨congrArg (fun fields => fetchGuards {s with regs := fields.1}) frame,
      descriptor s acc t actual⟩
  | error e t =>
    cases e <;> simp only [FetchOutcome, actual]
    all_goals first | exact True.intro | exact False.elim (fetchDescriptor_noUser_for_outcome s _ t actual)

private theorem field_guards (s : State) (value : Bool) :
    FetchOutcome s (SetBTypeCompatible value) (fun _ => True) :=
  fetchOutcomeFromRun (show SetBTypeCompatible value s =
    .ok () {s with regs := Register.BTypeCompatible.set value s.regs} from rfl) rfl trivial

private theorem a64Fetch_outcome {s : State} (pc : BitVec 64)
    (ready : ReadyAt s)
    (memOutcome : ∀ address acc before,
      fetchGuards before = fetchGuards s →
      acc.acctype = .AccessType_IFETCH → acc.tagchecked = false → acc.transactional = false →
      FetchOutcome before (AArch64_MemSingle_read address 4 acc true) (fun _ => True)) :
    FetchOutcome s (__FetchInstr pc) (fun _ => True) := by
  unfold __FetchInstr
  refine fetchOutcomeBind (outcome_of_frameOk s (FrameOk.ofQuiet (Quiet.bv _ _))) fun _ b hb _ => ?_
  refine fetchOutcomeBind (outcome_of_frameOk b (FrameOk.ofQuiet (Quiet.bv _ _))) fun _ c hc _ => ?_
  refine fetchOutcomeBind (outcome_of_frameOk c (FrameOk.ofQuiet (Quiet.boolAt _))) fun _ d hd _ => ?_
  refine fetchOutcomeBind (outcome_of_frameOk d (FrameOk.ofQuiet
    (by unfold undefined___InstrEnc; quiet_tac))) fun _ e he _ => ?_
  refine fetchOutcomeBind (outcome_of_frameOk e (FrameOk.ofQuiet (Quiet.bv _ _))) fun _ f hf _ => ?_
  refine fetchOutcomeBind (descriptor_is_fetch f) fun acc created hCreated descriptor => ?_
  refine fetchOutcomeBind (field_guards created false) fun _ guarded hGuarded _ => ?_
  have fFrame := hf.trans (he.trans (hd.trans (hc.trans hb)))
  have guardedFrame := hGuarded.trans (hCreated.trans fFrame)
  refine fetchOutcomeBind (fetchOutcomeOfEntry checkSoftwareStep_elevated
    (noActiveReady_of_fetchGuards guardedFrame ready)
    (fun cut actual => guardAfterStep guarded () cut actual)) fun _ stepped hs _ => ?_
  have steppedFrame := hs.trans guardedFrame
  have width := (noActiveReady_of_fetchGuards steppedFrame ready).1
  have stateRead : (readReg Register.PSTATE : SailM ProcState) stepped =
      .ok stepped.regs.PSTATE stepped := rfl
  refine fetchOutcomeBind (fetchOutcomeFromRun (p := fun v => v.nRW = 0#1) stateRead rfl width)
    fun state stepRead stateFrame widthRead => ?_
  simp only [widthRead, beq_self_eq_true, ite_true]
  have stepReadFrame := stateFrame.trans steppedFrame
  refine fetchOutcomeBind (fetchOutcomeOfEntry checkPCAlignment_elevated
    (noActiveReady_of_fetchGuards stepReadFrame ready)
    (fun cut actual => guardAfterAlign stepRead () cut actual)) fun _ aligned ha _ => ?_
  have readPC : PC_read () aligned = .ok aligned.regs._PC aligned := rfl
  refine fetchOutcomeBind (fetchOutcomeFromRun (p := fun _ => True) readPC rfl trivial)
    fun address atPC pcFrame _ => ?_
  have beforeMem := pcFrame.trans (ha.trans stepReadFrame)
  refine fetchOutcomeBind (memOutcome address acc atPC beforeMem
    descriptor.1 descriptor.2.1 descriptor.2.2) fun word read hr _ => ?_
  refine fetchOutcomeBind (fetchOutcomeOfEntry checkIllegalState_elevated
    (noActiveReady_of_fetchGuards (hr.trans beforeMem) ready)
    (fun cut actual => fetchGuard_illegal read () cut actual)) fun _ finished _ _ => ?_
  exact fetchOutcomePure finished (__InstrEnc.__A64, word)


end IsaWitness.Std.Exception
end
