/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

private theorem control_bits (s : State) (ctx : Active s) :
    (Register.MDSCR_EL1.get s.regs).getLsbD 0 = false ∧ (Register.MDSCR_EL1.get s.regs).getLsbD 15 = false := by
  obtain ⟨ss, mde⟩ := ((cycleExecReady_iff s).1 ctx.phase).1.off.mdscr
  exact ⟨by simpa [_get_MDSCR_EL1_Type_SS, Sail.BitVec.extractLsb] using congrArg (fun v : BitVec 1 => v.getLsbD 0) ss,
    by simpa [_get_MDSCR_EL1_Type_MDE, Sail.BitVec.extractLsb] using congrArg (fun v : BitVec 1 => v.getLsbD 0) mde⟩

local macro "msr_debug_normalize" : tactic => `(tactic|
  simp (config := {maxSteps := 50000}) only [DBGDSCRint_read, DBGDSCRext_read, EDSCR_read, EDSCR_write,
    _update_DBGDSCRint_Type_TXfull, _update_DBGDSCRext_Type_TXfull, _update_EDSCR_Type_TXfull,
    bind, EStateM.bind, pure, EStateM.pure, readReg, writeReg, PreSail.readReg_apply,
    PreSail.writeReg_apply, stateOf, Exception.edscrB, Register.MDSCR_EL1, Register.MDCCSR_EL0,
    Register._DBGDSCRint, Register._DBGDSCRext, Register._EDSCR, Regs.ref_BitVec_32,
    Regs.ref_BitVec_64, RegisterRef.get, RegisterRef.set, LocAlg.regmap_set_get,
    _get_MDSCR_EL1_Type_MDE, _get_MDSCR_EL1_Type_SS, _get_EDSCR_Type_HDE, _get_EDSCR_Type_TDA,
    _get_EDSCR_Type_STATUS, Mk_DBGDSCRint_Type, set_slice, Sail.BitVec.extractLsb,
    Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.update, BitVec.slice, Bit])

local macro "msr_debug_simp" : tactic => `(tactic|
  simp_all [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    Sail.BitVec.access, BitVec.getElem_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.update, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Bit,
    BitVec.slice, Sail.BitVec.extractLsb, Mk_DBGDSCRint_Type, set_slice])

local macro "msr_debug_fields" : tactic => `(tactic| (
  msr_debug_normalize
  ext i hi
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases_i with hx | hx | hx | hx | hx | hx <;> subst_vars <;> (first | omega | msr_debug_simp)))

private theorem mdscr_write (v : BitVec 64) (ss : v.getLsbD 0 = false) (mde : v.getLsbD 15 = false) :
    Keeps (writeReg Register.MDSCR_EL1 v : SailM PUnit) := by
  intro s ctx
  obtain ⟨ssOld, mdeOld⟩ := control_bits s ctx
  refine ⟨cycleExecReady_of_msrPhaseAgreement ?_ ctx.phase, ctx.encoding, ctx.hardware, ctx.enabled, ctx.tidcp⟩
  change MsrPhaseAgreement s.regs (Register.MDSCR_EL1.set v s.regs)
  change (s.regs.bank_BitVec_64 .MDSCR_EL1).getLsbD 0 = false at ssOld
  change (s.regs.bank_BitVec_64 .MDSCR_EL1).getLsbD 15 = false at mdeOld
  msr_phase_projections
  case ss => msr_debug_fields
  case mde => msr_debug_fields
  all_goals rfl

local macro "msr_transfer_field" : tactic => `(tactic| (
  simp only [EDSCR_read, EDSCR_write, _update_EDSCR_Type_TXfull, bind, EStateM.bind,
    pure, EStateM.pure, readReg, writeReg, PreSail.readReg_apply, PreSail.writeReg_apply,
    stateOf, Exception.edscrB, Register._EDSCR, Register.MDCCSR_EL0, Regs.ref_BitVec_32,
    Regs.ref_BitVec_64, RegisterRef.get, RegisterRef.set, LocAlg.regmap_set_get,
    _get_EDSCR_Type_HDE, _get_EDSCR_Type_TDA, _get_EDSCR_Type_STATUS]
  simp (disch := decide) only [Kit.BitFieldSummary.extract_update_below]))

/-- MDCCSR supplies only the two transfer-status bits in the EDSCR read view. -/
theorem mdccsr_write (v : BitVec 64) : Keeps (writeReg Register.MDCCSR_EL0 v : SailM PUnit) := by
  intro s ctx
  refine ⟨cycleExecReady_of_msrPhaseAgreement ?_ ctx.phase, ctx.encoding, ctx.hardware, ctx.enabled, ctx.tidcp⟩
  change MsrPhaseAgreement s.regs (Register.MDCCSR_EL0.set v s.regs)
  msr_phase_projections
  case hde => msr_transfer_field
  case tda => msr_transfer_field
  case status => msr_transfer_field
  all_goals rfl

private theorem readMdscr_bind {α : Type} (k : BitVec 64 → SailM α)
    (rest : ∀ v, v.getLsbD 0 = false → v.getLsbD 15 = false → Keeps (k v)) :
    Keeps (readReg Register.MDSCR_EL1 >>= k) := by
  intro s ctx
  obtain ⟨ss, mde⟩ := control_bits s ctx
  exact rest _ ss mde s ctx

private theorem readInt_bind {α : Type} (k : BitVec 32 → SailM α)
    (rest : ∀ v, v.getLsbD 15 = false → Keeps (k v)) : Keeps (DBGDSCRint_read () >>= k) := by
  intro s ctx
  obtain ⟨_, mde⟩ := control_bits s ctx
  change (s.regs.bank_BitVec_64 .MDSCR_EL1).getLsbD 15 = false at mde
  unfold DBGDSCRint_read
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure]
  refine rest _ ?_ s ctx
  msr_debug_normalize
  msr_debug_simp

private theorem readExt_bind {α : Type} (k : BitVec 32 → SailM α)
    (rest : ∀ v, v.getLsbD 0 = false → v.getLsbD 15 = false → Keeps (k v)) :
    Keeps (DBGDSCRext_read () >>= k) := by
  intro s ctx
  obtain ⟨ss, mde⟩ := control_bits s ctx
  change (s.regs.bank_BitVec_64 .MDSCR_EL1).getLsbD 0 = false at ss
  change (s.regs.bank_BitVec_64 .MDSCR_EL1).getLsbD 15 = false at mde
  unfold DBGDSCRext_read DBGDSCRint_read
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure]
  refine rest _ ?_ ?_ s ctx <;> msr_debug_normalize <;> msr_debug_simp

open Lean Elab Tactic in
local elab "msr_debug_read " source:ident : tactic => do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let p := t.getAppArgs.back!.consumeMData
  guard (p.getAppFn.isConstOf ``Bind.bind)
  let args := p.getAppArgs
  let lhs := args[args.size - 2]!.consumeMData
  let reg ← resolveGlobalConstNoOverload source
  guard (lhs.getAppFn.isConstOf reg || ((lhs.getAppFn.isConstOf ``ArmFull.readReg ||
    lhs.getAppFn.isConstOf ``PreSail.readReg) && lhs.getAppArgs.any (fun a => a.consumeMData.isConstOf reg)))

open Lean Elab Tactic in
local elab "msr_debug_write " source:ident : tactic => do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let p := t.getAppArgs.back!.consumeMData
  guard (p.getAppFn.isConstOf ``ArmFull.writeReg || p.getAppFn.isConstOf ``PreSail.writeReg)
  let reg ← resolveGlobalConstNoOverload source
  guard (p.getAppArgs.any (fun a => a.consumeMData.isConstOf reg))

private theorem int_write (v : BitVec 32) (mde : v.getLsbD 15 = false) :
    Keeps (DBGDSCRint_write v) := by
  unfold DBGDSCRint_write
  repeat' first
    | (msr_debug_read Register.MDSCR_EL1; refine readMdscr_bind _ (fun word ssOld mdeOld => ?_))
    | (msr_debug_write Register.MDSCR_EL1; apply mdscr_write <;> msr_debug_simp)
    | (msr_debug_write Register.MDCCSR_EL0; exact mdccsr_write _)
    | msr_step_no_unfold

private theorem ext_write (v : BitVec 32) (ss : v.getLsbD 0 = false) (mde : v.getLsbD 15 = false) :
    Keeps (DBGDSCRext_write v) := by
  unfold DBGDSCRext_write
  repeat' first
    | (msr_debug_read DBGDSCRint_read; refine readInt_bind _ (fun word mdeOld => ?_))
    | (msr_debug_read Register.MDSCR_EL1; refine readMdscr_bind _ (fun word ssOld mdeOld => ?_))
    | (ev_head ArmFull.Functions.DBGDSCRint_write; apply int_write; msr_debug_simp)
    | (msr_debug_write Register.MDSCR_EL1; apply mdscr_write <;> msr_debug_simp)
    | msr_step_no_unfold

/-- The paired debug reads and TXfull writes in the actual DTR wrapper preserve the active cycle. -/
theorem txInt_keeps : Keeps (do let w ← DBGDSCRint_read (); DBGDSCRint_write (_update_DBGDSCRint_Type_TXfull w 1#1)) := by
  apply readInt_bind
  intro w mde
  apply int_write
  simp only [_update_DBGDSCRint_Type_TXfull]
  msr_debug_simp

theorem txExt_keeps : Keeps (do let w ← DBGDSCRext_read (); DBGDSCRext_write (_update_DBGDSCRext_Type_TXfull w 1#1)) := by
  apply readExt_bind
  intro w ss mde
  apply ext_write <;> simp only [_update_DBGDSCRext_Type_TXfull] <;> msr_debug_simp

theorem txEdscr_keeps : Keeps (do let v ← EDSCR_read (); EDSCR_write (_update_EDSCR_Type_TXfull v 1#1)) := by
  apply presCycleReady_of_pres (endReady := fun _ (ctx : Active _) => exec_to_end ctx.phase)
  intro s ctx
  refine ⟨cycleExecReady_of_msrPhaseAgreement ?_ ctx.phase, ctx.encoding, ctx.hardware, ctx.enabled, ctx.tidcp⟩
  msr_phase_projections
  case hde => msr_transfer_field
  case tda => msr_transfer_field
  case status => msr_transfer_field
  all_goals rfl

end IsaWitness.Chip.GB10.MsrPhase
end
