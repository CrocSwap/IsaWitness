/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWriteWrapperRules
public import IsaWitness.Chip.GB10.MrsReadPhaseHelpers
public import IsaWitness.Chip.GB10.MsrDebugTransferPhase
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
set_option maxHeartbeats 200000
set_option diagnostics.threshold 5000
#msr_gen ArmFull.Functions.UsePrimarySpaceEL10
#msr_gen ArmFull.Functions.UsePrimarySpaceEL2
#msr_gen ArmFull.Functions.SPE_PMBIDR_P_Read
#msr_gen ArmFull.Functions.getISR
theorem Known.ArmFull.Functions.getCacheID (level : Int) (data : Bool) :
    Keeps (_root_.ArmFull.Functions.getCacheID level data) := by
  unfold _root_.ArmFull.Functions.getCacheID
  refine bind_keeps (read_keeps _) (fun w => ?_)
  refine bind_keeps ?_ (fun _ => ?_)
  · msr_steps_no_unfold
  · split <;> msr_steps_no_unfold
#msr_gen ArmFull.Functions.CacheConfigRead
#msr_gen ArmFull.Functions.AArch64_CheckNVCondsIfCurrentEL
#msr_gen ArmFull.Functions.ExternalInvasiveDebugEnabled
#msr_gen ArmFull.Functions.ExternalSecureInvasiveDebugEnabled
#msr_gen ArmFull.Functions.GetBRBENumRecords
#msr_gen ArmFull.Functions.genRandomNum

end IsaWitness.Chip.GB10.MsrPhase
end
