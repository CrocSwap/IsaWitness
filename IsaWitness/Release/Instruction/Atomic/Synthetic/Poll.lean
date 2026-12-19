/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.RamDefs
public import IsaWitness.Cycle.Interface.Outcome

public section
namespace IsaWitness.Release.Instruction.Atomic.Synthetic
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private noncomputable def skipped : Bool :=
  match cycleDraws st with
  | .ok req s => match TakePendingInterrupts req s with
    | .ok false _ => true
    | _ => false
  | _ => false

theorem pollSkip : ∃ req u v, cycleDraws st = .ok req u ∧
    TakePendingInterrupts req u = .ok false v := by
  have h : skipped = true := by decide +kernel
  unfold skipped at h
  split at h
  · split at h
    · exact ⟨_, _, _, by assumption, by assumption⟩
    · cases h
  · cases h

end IsaWitness.Release.Instruction.Atomic.Synthetic
