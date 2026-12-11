/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhaseRules
public import IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Chip
import all IsaWitness.Chip.Discharge
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrPhaseAgreement
import Lean

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Known.ArmFull.Functions
theorem read_gpr : ∀ n, Keeps (_root_.ArmFull.Functions.read_gpr n) := by
  intro n; unfold _root_.ArmFull.Functions.read_gpr
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => exact read_keeps _
  | _ + 30 => exact read_keeps _

theorem get_R : ∀ n, Keeps (_root_.ArmFull.Functions.get_R n) := by
  intro n; unfold _root_.ArmFull.Functions.get_R; msr_steps_no_unfold

theorem X_read : ∀ n w, Keeps (_root_.ArmFull.Functions.X_read n w) := by
  intro n w; unfold _root_.ArmFull.Functions.X_read; msr_steps_no_unfold

theorem write_gpr : ∀ n v, Keeps (_root_.ArmFull.Functions.write_gpr n v) := by
  intro n v; unfold _root_.ArmFull.Functions.write_gpr
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
      msr_concrete_write
  | _ + 30 => msr_concrete_write

theorem set_R : ∀ n v, Keeps (_root_.ArmFull.Functions.set_R n v) := by
  intro n v; unfold _root_.ArmFull.Functions.set_R; msr_steps_no_unfold

theorem X_set : ∀ n w v, Keeps (_root_.ArmFull.Functions.X_set n w v) := by
  intro n w v; unfold _root_.ArmFull.Functions.X_set; msr_steps_no_unfold

theorem AArch64_ImpDefSysRegWrite : ∀ op0 op1 crn crm op2 t,
    Keeps (_root_.ArmFull.Functions.AArch64_ImpDefSysRegWrite op0 op1 crn crm op2 t) := by
  intro op0 op1 crn crm op2 t; unfold _root_.ArmFull.Functions.AArch64_ImpDefSysRegWrite; msr_steps_no_unfold

end Known.ArmFull.Functions

end IsaWitness.Chip.GB10.MsrPhase
end
