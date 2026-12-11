/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleHintWaitChecks
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleHintWaitWfeFrame
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleHintWaitWfiFrame
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMsrImmediateLeaves
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Pair

/-! Paired successful waits and SEVL for the system HINT decoder. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak IsaWitness.Std.Kit.Core.SuccessFrame

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem paired_of_wait_frame {m : SailM Unit}
    (checked : Checked m) (frame : Preserves waitFrameView m) : NoEventPair m := by
  intro D s t a b low left right
  have af := frame s () a left
  have bf := frame t () b right
  have ae : a.events = s.events := congrArg (·.events) af
  have be : b.events = t.events := congrArg (·.events) bf
  have aa : AppendsEvents s a [] := by simp [AppendsEvents, ae]
  have ba : AppendsEvents t b [] := by simp [AppendsEvents, be]
  have input : WalkPair s t :=
    ⟨low.regs, congrArg (·.choiceState) low.rest, congrArg (·.choiceOcc) low.rest⟩
  obtain ⟨_, _, after⟩ := checked.2 input left right aa ba (by simp [ReadsAgree])
  refine ⟨ae, be, ⟨after.pair.regs, ?_, ?_⟩⟩
  · have am : a.mem = s.mem := congrArg (·.mem) af
    have bm : b.mem = t.mem := congrArg (·.mem) bf
    simpa only [am, bm] using low.mem
  · calc
      {a with regs := b.regs, mem := b.mem, events := b.events} =
          {s with regs := b.regs, mem := b.mem, events := b.events, choiceState := a.choiceState, choiceOcc := a.choiceOcc} :=
        congrArg (fun u : IsaWitness.Std.State =>
          {u with regs := b.regs, mem := b.mem, events := b.events, choiceState := a.choiceState, choiceOcc := a.choiceOcc}) af
      _ = {t with regs := b.regs, mem := b.mem, events := b.events, choiceState := b.choiceState, choiceOcc := b.choiceOcc} := by
        rw [after.pair.oracle, after.pair.occurrences]
        exact congrArg (fun u : IsaWitness.Std.State =>
          {u with regs := b.regs, mem := b.mem, events := b.events, choiceState := b.choiceState, choiceOcc := b.choiceOcc}) low.rest
      _ = b :=
        (congrArg (fun u : IsaWitness.Std.State =>
          {u with regs := b.regs, mem := b.mem, events := b.events, choiceState := b.choiceState, choiceOcc := b.choiceOcc}) bf).symm

theorem exactWfe_pair : NoEventPair (execute_aarch64_instrs_system_hints .SystemHintOp_WFE) :=
  paired_of_wait_frame (C6WalkQueryLeaf.ArmFull.Functions.Hint_WFE _ _) wfe_frame

theorem exactWfi_pair : NoEventPair (execute_aarch64_instrs_system_hints .SystemHintOp_WFI) :=
  paired_of_wait_frame (C6WalkQueryLeaf.ArmFull.Functions.Hint_WFI _ _) wfi_frame

theorem exactSevl_pair : NoEventPair (execute_aarch64_instrs_system_hints .SystemHintOp_SEVL) := by
  intro D s t a b low left right
  let setEvent := Register.EventRegister.set 1#1
  have ran (u : IsaWitness.Std.State) :
      execute_aarch64_instrs_system_hints .SystemHintOp_SEVL u =
        .ok () { u with regs := setEvent u.regs } := rfl
  rw [ran] at left right
  obtain rfl := (EStateM.Result.ok.inj left).2
  obtain rfl := (EStateM.Result.ok.inj right).2
  exact ⟨rfl, rfl, ⟨congrArg setEvent low.regs, low.mem,
    congrArg (fun u : IsaWitness.Std.State => {u with regs := setEvent u.regs}) low.rest⟩⟩

