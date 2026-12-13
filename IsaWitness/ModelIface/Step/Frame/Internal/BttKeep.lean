/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Frame.Internal.BttKeep.Gen2

variable [IsaWitness.ModelIface.Step.StepFacts]
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option Elab.async false
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.UserView.Btt
set_option autoImplicit false
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (fin)

#prop_gen_slice ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate
    IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto 1120 1673 by btt_free
#prop_gen_slice ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register
    IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto 0 1752 by btt_free

namespace BP
set_option maxRecDepth 100000
theorem bxWritePC (a : BitVec 32) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BXWritePC a b) := by
  unfold BXWritePC; btt_free
theorem branchWritePC (a : BitVec 32) (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (BranchWritePC a b) := by
  unfold BranchWritePC; btt_free
theorem branchImm (b : BranchType) (offset : BitVec 64) (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (execute_aarch64_instrs_branch_unconditional_immediate b offset) := by
  unfold execute_aarch64_instrs_branch_unconditional_immediate; btt_free
theorem branchReg (b : BranchType) (m n : Nat) (pac sp keyA : Bool)
    (hb : b ≠ BranchType.BranchType_RESET) :
    BttKeep (execute_aarch64_instrs_branch_unconditional_register b m n pac sp keyA) := by
  unfold execute_aarch64_instrs_branch_unconditional_register; btt_free
end BP

/-- `BttAuto.f : ∀ xs, BttKeep (f xs)` for every monadic Sail function reachable from `root`. -/
macro "#btt_gen " root:ident : command =>
  `(#prop_gen $root IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto by
    btt_free)
macro "#btt_gen_stage " root:ident small:num big:num stage:num part:num : command =>
  `(#prop_gen_stage $root IsaWitness.Std.UserView.Btt.BttKeep IsaWitness.Std.UserView.Btt.BttAuto
    $small $big $stage $part by btt_free)


end IsaWitness.Std.UserView.Btt
