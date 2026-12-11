/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhaseEffects
public import IsaWitness.Chip.GB10.MsrDebugTransferPhase
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadSelection
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsSelectorTable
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

#msr_gen ArmFull.Functions.__UNKNOWN_bits
#msr_gen ArmFull.Functions.__get_FPCR
#msr_gen ArmFull.Functions.AMEVCNTR0_EL0_read
#msr_gen ArmFull.Functions.__get_PMCR_EL0
#msr_gen ArmFull.Functions.DBGDTR_EL0_read__1
#msr_gen ArmFull.Functions.AArch64_ImpDefSysRegRead

#msr_gen ArmFull.Functions.HaveFGTExt
#msr_gen ArmFull.Functions.HaveFeatTIDCP1
#msr_gen ArmFull.Functions.HaveIDSExt

/-- The genuine unallocated MRS handler can take the routed ID trap or reach an ordinary exception. -/
theorem readFallback (op0 : BitVec 2) (op1 op2 : BitVec 3) (crn crm : BitVec 4) (rt : Int) :
    Keeps (AArch64_UnallocatedSysRegAccess op0 op1 crn op2 crm true rt) := by
  unfold AArch64_UnallocatedSysRegAccess
  msr_steps_no_unfold
  all_goals apply trap_keeps
  all_goals first | decide | (split <;> decide)

theorem readCase {α : Type} {tested : Bool} {handler : α} {tail : List (Bool × α)}
    {applyHandler : α → SailM Unit} {other : SailM Unit}
    (hit : Keeps (applyHandler handler)) (miss : Keeps (MrsDispatch.selectFirst tail applyHandler other)) :
    Keeps (MrsDispatch.selectFirst ((tested,handler) :: tail) applyHandler other) := by
  cases tested <;> assumption

end IsaWitness.Chip.GB10.MsrPhase
end
