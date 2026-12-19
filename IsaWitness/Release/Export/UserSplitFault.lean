/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSplitAfter

public import IsaWitness.Release.Export.UserSplitLeaves
public import IsaWitness.ModelIface.Step.Export.UserEightRead

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate.Proof
open IsaWitness.Release.Instruction.Syndrome

private def faulted (a : Alt) : Bool :=
  match a.outcome with
  | .fault _ _ => true
  | _ => false

theorem cleared_fault :
    ∀ a ∈ (translate cHigh (memOf initial) (accessOf simd true) 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l := by
  intro a ha
  rw [initial_mem] at ha
  have check : (translate cHigh (fun x => (peekByte x).getD 0) (accessOf simd true)
    0x1000#64).alts.all faulted = true := by decide +kernel
  have fail := List.all_eq_true.mp check a ha
  unfold faulted at fail
  split at fail
  · exact ⟨_,_,by assumption⟩
  · cases fail

end IsaWitness.Release.Instruction.Lanes.Split
