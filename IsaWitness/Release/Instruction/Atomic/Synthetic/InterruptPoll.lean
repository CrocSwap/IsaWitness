/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.InterruptState
public import IsaWitness.Cycle.Interface.Outcome

public section
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2000000

private noncomputable def interrupted : Bool :=
  match cycleDraws pending with
  | .ok req s => match TakePendingInterrupts req s with
    | .error (.User (.Error_ExceptionTaken ())) _ => true
    | _ => false
  | _ => false

theorem interruptTaken :
    ∃ req t, cycleDraws pending = .ok req pending ∧
      TakePendingInterrupts req pending = .error (.User (.Error_ExceptionTaken ())) t := by
  have h : interrupted = true := by decide +kernel
  have drawn : ∃ req, cycleDraws pending = .ok req pending := ⟨_, rfl⟩
  obtain ⟨req, draw⟩ := drawn
  unfold interrupted at h
  rw [draw] at h
  change (match TakePendingInterrupts req pending with
    | .error (.User (.Error_ExceptionTaken ())) _ => true
    | _ => false) = true at h
  split at h
  · exact ⟨req, _, draw, by assumption⟩
  · cases h

end IsaWitness.Release.Instruction.Atomic.Synthetic
