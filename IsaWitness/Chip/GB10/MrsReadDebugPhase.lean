/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MsrWriteWrapperRules
import all IsaWitness.Chip.GB10.MsrDebugTransferPhase
public import IsaWitness.Chip.GB10.MsrWritePhaseRules
public import IsaWitness.Std.Kit.Pilot.BitFieldSummary
public import IsaWitness.Std.Model.Closure.Core
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Chip.GB10.MsrWritePhase
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrPhaseAgreement
import all IsaWitness.Std.UserView.Agreement.Internal.FlagQueryAgreement
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Arch.Exception.Internal.Run
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip
import all IsaWitness.Chip.Discharge
import Lean

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10.MsrPhase
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView IsaWitness.Std.Kit.Closure
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false


local macro "mrs_rx_bits" : tactic => `(tactic|
  simp_all [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    Sail.BitVec.access, BitVec.getElem_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.update, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Bit,
    BitVec.slice, Sail.BitVec.extractLsb, Mk_DBGDSCRint_Type, set_slice])

local macro "mrs_rx_fields" : tactic => `(tactic| (
  simp only [EDSCR_read, EDSCR_write, _update_EDSCR_Type_RXfull, bind, EStateM.bind,
    pure, EStateM.pure, readReg, writeReg, PreSail.readReg_apply, PreSail.writeReg_apply,
    stateOf, Exception.edscrB, Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32,
    Regs.ref_BitVec_64, RegisterRef.get, RegisterRef.set, LocAlg.regmap_set_get,
    _get_EDSCR_Type_HDE, _get_EDSCR_Type_TDA, _get_EDSCR_Type_STATUS]
  simp (disch := decide) only [Kit.BitFieldSummary.extract_update_below]))

theorem rxInt_keeps : Keeps (do let w ← DBGDSCRint_read (); DBGDSCRint_write (_update_DBGDSCRint_Type_RXfull w 0#1)) := by
  apply readInt_bind
  intro w mde
  apply int_write
  simp only [_update_DBGDSCRint_Type_RXfull]
  mrs_rx_bits

theorem rxExt_keeps : Keeps (do let w ← DBGDSCRext_read (); DBGDSCRext_write (_update_DBGDSCRext_Type_RXfull w 0#1)) := by
  apply readExt_bind
  intro w ss mde
  apply ext_write <;> simp only [_update_DBGDSCRext_Type_RXfull] <;> mrs_rx_bits

theorem rxEdscr_keeps : Keeps (do let v ← EDSCR_read (); EDSCR_write (_update_EDSCR_Type_RXfull v 0#1)) := by
  apply presCycleReady_of_pres (endReady := fun _ (ctx : Active _) => exec_to_end ctx.phase)
  intro s ctx
  refine ⟨cycleExecReady_of_msrPhaseAgreement ?_ ctx.phase, ctx.encoding, ctx.hardware, ctx.enabled, ctx.tidcp⟩
  msr_phase_projections
  case hde => mrs_rx_fields
  case tda => mrs_rx_fields
  case status => mrs_rx_fields
  all_goals rfl


end IsaWitness.Chip.GB10.MsrPhase
end
