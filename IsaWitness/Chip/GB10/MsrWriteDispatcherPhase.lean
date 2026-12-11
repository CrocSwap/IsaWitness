/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhaseSegment0
public import IsaWitness.Chip.GB10.MsrWritePhaseSegment1
public import IsaWitness.Chip.GB10.MsrWritePhaseSegment2
public import IsaWitness.Chip.GB10.MsrWritePhaseSegment3
public import IsaWitness.Chip.GB10.MsrWritePhaseSegment4
public import IsaWitness.Chip.GB10.MsrWritePhaseSegment5
public import IsaWitness.Chip.GB10.MsrWritePhaseSegment6
public import IsaWitness.Chip.GB10.MsrWritePhaseSegment7
public import IsaWitness.Std.Model.Closure.Core
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.Kit.Closure
namespace IsaWitness.Chip.GB10.MsrPhase
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
/-- The generated MSR dispatcher, including its final unallocated-register path,
carries the cycle phase for every selector and source register argument. -/
theorem Known.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) :
    Keeps (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite el op0 op1 crn op2 crm t) := by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_SysRegWrite
  msr_steps_no_unfold

end IsaWitness.Chip.GB10.MsrPhase
end
