/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/

module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarMemoryExecuteBtt
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Btt
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
public section

namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

theorem BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx
    (datasize : Nat) (memop : MemOp) (n : Nat)
  (nontemporal : Bool) (offset : BitVec 64) (postindex rt_unknown : Bool) (t t2 : Nat)
      (tagchecked wback : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx datasize
             memop n nontemporal offset postindex rt_unknown t t2 tagchecked wback) :=
      by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx
  btt_free


theorem BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc
    (datasize : Nat) (memop : MemOp) (n : Nat)
  (nontemporal : Bool) (offset : BitVec 64) (postindex rt_unknown : Bool) (t t2 : Nat)
      (tagchecked wback : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc datasize
             memop n nontemporal offset postindex rt_unknown t t2 tagchecked wback) :=
      by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc
  btt_free


end IsaWitness.Std.UserView.Btt

end
