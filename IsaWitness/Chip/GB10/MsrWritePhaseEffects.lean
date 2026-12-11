/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWritePhaseQueries
public import IsaWitness.Chip.GB10.MsrWritePhaseRegisters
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
#msr_gen ArmFull.Functions.EffectiveMDSELR_EL1_BANK
-- DBGDTR_EL0_write times out at #prop_gen's fixed 200000 heartbeats in the fresh tree's module view;
-- prove it first with a larger budget (its callees are already proven above). #msr_gen then skips it.
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
theorem _root_.IsaWitness.Chip.GB10.MsrPhase.Known.ArmFull.Functions.DBGDTR_EL0_write :
    prop_stmt% @_root_.ArmFull.Functions.DBGDTR_EL0_write @IsaWitness.Chip.GB10.MsrPhase.Keeps := by
  intros
  first | (delta _root_.ArmFull.Functions.DBGDTR_EL0_write; ev_head WellFounded.Nat.fix) | (delta _root_.ArmFull.Functions.DBGDTR_EL0_write; ev_head_unary) | unfold _root_.ArmFull.Functions.DBGDTR_EL0_write
  (msr_steps)
  done
#msr_gen ArmFull.Functions.DBGDTR_EL0_write
#msr_gen ArmFull.Functions.AMEVCNTR0_EL0_set
#msr_gen ArmFull.Functions.__set_CNTHPS_CTL_EL2
#msr_gen ArmFull.Functions.__set_CNTHP_CTL_EL2
#msr_gen ArmFull.Functions.__set_CNTHVS_CTL_EL2
#msr_gen ArmFull.Functions.__set_CNTHV_CTL_EL2
#msr_gen ArmFull.Functions.__set_CNTP_CTL_EL0
#msr_gen ArmFull.Functions.__set_CNTV_CTL_EL0
theorem Known.ArmFull.Functions.__set_FPCR (v : BitVec 64) : Keeps (_root_.ArmFull.Functions.__set_FPCR v) := by
  intro s ctx
  rw [SysTable.fpcr_set]
  exact ⟨cycleExecReady_fpcr s _ ctx.phase, ctx.encoding, ctx.hardware, ctx.enabled, ctx.tidcp⟩
#msr_gen ArmFull.Functions.__set_PMCR_EL0
#msr_gen ArmFull.Functions.SetPSTATE_SVCR

end IsaWitness.Chip.GB10.MsrPhase
end
