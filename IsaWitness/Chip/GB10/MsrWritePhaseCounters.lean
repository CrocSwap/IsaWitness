/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhaseEffects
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
import all IsaWitness.Std.Arch.SysTableFpModel
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SystemWritePhase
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
#msr_gen ArmFull.Functions.DBGOSLSR_read
#msr_gen ArmFull.Functions.DBGOSLSR_write
#msr_gen ArmFull.Functions.DBGDTR_EL0_read__1
#msr_gen ArmFull.Functions.AArch64_ClearEventCounters
#msr_gen ArmFull.Functions.AArch64_PMUSwIncrement
#msr_gen ArmFull.Functions.PMUCounterMask
#msr_gen ArmFull.Functions.CurrentSecurityState
#msr_gen ArmFull.Functions.GetNumEventCounters
end IsaWitness.Chip.GB10.MsrPhase
end
