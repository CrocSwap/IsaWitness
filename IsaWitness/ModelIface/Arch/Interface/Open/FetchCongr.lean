/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl

@[expose] public section
/-!
# FetchCongr OPEN facts (D853/D862)

v10 `UserView.Fetch.Internal.FetchCongr` proves these by `#prop_gen` closures (336 functions per
register; a 40-function slice is past the 20 s cap). A new class, not new fields of
`Fetch.FetchControl.Facts` (C2f: frozen classes take no new fields). Named on the release card.
-/

namespace IsaWitness.Std.UserView
open ArmFull ArmFull.Functions Sail
open Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Mem IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
/-- OPEN: the fetch prelude's register writes commute with what the fetch reads. -/
class _root_.IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open : Prop where
  /-- The fetch prelude's `BTypeCompatible` write commutes with `cfgAt`. -/
  cfgAt_Btype : ∀ (s : State) (b : Bool) (va : BitVec 64),
      cfgAt (IsaWitness.Std.Kit.Closure.WKeep.W Register.BTypeCompatible b s) va = cfgAt s va
  /-- The fetch prelude's `__InstructionStep` write commutes with `cfgAt`. -/
  cfgAt_Step : ∀ (s : State) (b : Bool) (va : BitVec 64),
      cfgAt (IsaWitness.Std.Kit.Closure.WKeep.W Register.__InstructionStep b s) va = cfgAt s va
  /-- The fetch prelude's `InGuardedPage` write commutes with `cfgAt`. -/
  cfgAt_Igp : ∀ (s : State) (b : Bool) (va : BitVec 64),
      cfgAt (IsaWitness.Std.Kit.Closure.WKeep.W Register.InGuardedPage b s) va = cfgAt s va
  /-- Both prelude writes keep `AArch64_S1Enabled` (v10 `BtypeAuto`/`StepAuto`). -/
  keep_AArch64_S1Enabled : ∀ x0 x1,
      IsaWitness.Std.Kit.Closure.WKeep.WKeep Register.BTypeCompatible
        (ArmFull.Functions.AArch64_S1Enabled x0 x1) ∧
      IsaWitness.Std.Kit.Closure.WKeep.WKeep Register.__InstructionStep
        (ArmFull.Functions.AArch64_S1Enabled x0 x1)
  /-- Both prelude writes keep `CurrentSecurityState` (v10 `BtypeAuto`/`StepAuto`). -/
  keep_CurrentSecurityState : ∀ x0,
      IsaWitness.Std.Kit.Closure.WKeep.WKeep Register.BTypeCompatible
        (ArmFull.Functions.CurrentSecurityState x0) ∧
      IsaWitness.Std.Kit.Closure.WKeep.WKeep Register.__InstructionStep
        (ArmFull.Functions.CurrentSecurityState x0)
  /-- Both prelude writes keep `AArch64_GenerateDebugExceptions` (v10 `BtypeAuto`/`StepAuto`). -/
  keep_AArch64_GenerateDebugExceptions : ∀ x0,
      IsaWitness.Std.Kit.Closure.WKeep.WKeep Register.BTypeCompatible
        (ArmFull.Functions.AArch64_GenerateDebugExceptions x0) ∧
      IsaWitness.Std.Kit.Closure.WKeep.WKeep Register.__InstructionStep
        (ArmFull.Functions.AArch64_GenerateDebugExceptions x0)
  /-- Both prelude writes keep `HaltOnBreakpointOrWatchpoint` (v10 `BtypeAuto`/`StepAuto`). -/
  keep_HaltOnBreakpointOrWatchpoint : ∀ x0,
      IsaWitness.Std.Kit.Closure.WKeep.WKeep Register.BTypeCompatible
        (ArmFull.Functions.HaltOnBreakpointOrWatchpoint x0) ∧
      IsaWitness.Std.Kit.Closure.WKeep.WKeep Register.__InstructionStep
        (ArmFull.Functions.HaltOnBreakpointOrWatchpoint x0)
end IsaWitness.Std.UserView
