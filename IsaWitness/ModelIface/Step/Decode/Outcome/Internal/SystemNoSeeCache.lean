/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeeTranslation
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.SystemNoSeePhysical
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

/-! Virtual-address data and instruction cache operations exclude decoder retry in every initial
    state. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail IsaWitness.Std.Kit.Tools.NoUser
open ArmFull ArmFull.Functions IsaWitness.Std.UserView.Decode
public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 28000
#system_nonsee ArmFull.Functions.AArch64_DC
#system_nonsee ArmFull.Functions.AArch64_IC__1
#system_nonsee ArmFull.Functions.AArch64_MemZero
end

namespace IsaWitness.Std.UserView.Decode
public section
theorem noSee_of_source {α : Type} {a : SailM α} (h : NoUserBut nonSee a) (s : State) :
    NoSee (a s) := by
  cases out : a s with
  | ok v t => trivial
  | error err t =>
    cases err <;> try trivial
    exact h _ _ _ out

theorem aarch64MemZero_noSee (val : BitVec 64) (kind : CacheType) (s : State) :
    NoSee (AArch64_MemZero val kind s) :=
  noSee_of_source (SystemNoSee.ArmFull.Functions.AArch64_MemZero val kind) s

theorem aarch64DataCache_noSee (val : BitVec 64) (kind : CacheType) (op : CacheOp)
    (scope : CacheOpScope) (s : State) : NoSee (AArch64_DC val kind op scope s) :=
  noSee_of_source (SystemNoSee.ArmFull.Functions.AArch64_DC val kind op scope) s

theorem aarch64InstructionCacheVA_noSee (val : BitVec 64) (scope : CacheOpScope) (s : State) :
    NoSee (AArch64_IC__1 val scope s) :=
  noSee_of_source (SystemNoSee.ArmFull.Functions.AArch64_IC__1 val scope) s
end
end IsaWitness.Std.UserView.Decode
