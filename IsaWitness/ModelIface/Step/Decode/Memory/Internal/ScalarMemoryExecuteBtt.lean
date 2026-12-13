/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Frame.Internal.BttCycle
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Btt
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
public section

/-! Branch-type framing for the generated general-register immediate memory execute leaf. -/

namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

theorem BttAuto.ArmFull.Functions.undefined_PrefetchHint (l : ChoiceLabel) (u : Unit) :
    BttKeep (_root_.ArmFull.Functions.undefined_PrefetchHint l u) := by
  apply of_frame
  intro s
  rfl

theorem BttAuto.ArmFull.Functions.SPESampleGeneralPurposeLoadStore (u : Unit) :
    BttKeep (_root_.ArmFull.Functions.SPESampleGeneralPurposeLoadStore u) := by
  cases u
  apply of_frame
  intro s
  rfl

theorem BttAuto.ArmFull.Functions.AArch64_SPAlignmentFault (u : Unit) :
    BttKeep (_root_.ArmFull.Functions.AArch64_SPAlignmentFault u) := by
  unfold _root_.ArmFull.Functions.AArch64_SPAlignmentFault
  btt_free

theorem BttAuto.ArmFull.Functions.Prefetch (address : BitVec 64) (op : BitVec 5) :
    BttKeep (_root_.ArmFull.Functions.Prefetch address op) := by
  unfold _root_.ArmFull.Functions.Prefetch
  btt_free

theorem BttAuto.ArmFull.Functions.CheckSPAlignment (u : Unit) :
    BttKeep (_root_.ArmFull.Functions.CheckSPAlignment u) := by
  unfold _root_.ArmFull.Functions.CheckSPAlignment
  btt_free

theorem
    BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
    (dsz : Nat) (memop : MemOp) (n : Nat) (wback : Bool) (offset : BitVec 64) (postIndex : Bool)
    (regsize : Nat) (signed nontemporal : Bool) (t : Nat) (tagchecked unprivileged ordered : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
      dsz memop n wback offset postIndex regsize signed nontemporal t tagchecked unprivileged
          ordered) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
  btt_free

end IsaWitness.Std.UserView.Btt


end
