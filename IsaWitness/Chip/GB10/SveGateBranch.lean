/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAccessBranch
import all IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
public import IsaWitness.Chip.GB10.SveGateReceipt
public import IsaWitness.Chip.GB10.SveAccessTrace
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Defs
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Chip.GB10.SveMemoryTerminal
import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Chip.GB10.SveMemoryRelease
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveLengthTerminal
public import IsaWitness.Chip.GB10.SveMemoryDecode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Chip.GB10.SveCntdAccess
public import IsaWitness.Chip.GB10.SveCntdTrap
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult

import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open Forms.Sve LdstKit

open BtiStep IsaWitness.Std.Exception.Drive

/-- Both the branch-target and access exceptions set the entry branch latch. -/
theorem sve_gate_branch (bti : Bool) (s : IsaWitness.Std.State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {z : IsaWitness.Std.State}
    (ran : (gate bti (EodCases.eodW bti (checkSVE .done))).run s =
      .error (.User (.Error_ExceptionTaken ())) z) : z.regs.__BranchTaken = true := by
  have sve : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)
  have on : enabled s.regs = true := by simp [enabled, sve]
  simp only [gate, testRegs, Prog.run_test, on, ite_true] at ran
  have access (bad : (checkSVE .done).run s = .error (.User (.Error_ExceptionTaken ())) z) :
      z.regs.__BranchTaken = true :=
    (sve_access_branch s cfg phase encoding matched bad rfl).2
  cases bti
  · exact access ran
  cases fault : btiFault s
  · apply access
    simpa only [EodCases.eodW, ite_true, Prog.run_test, fault, Bool.false_eq_true, ite_false] using ran
  · have step := ((cycleExecReady_iff s).1 phase).1
    obtain ⟨_,before,⟨rec,_,_,_,rfl⟩,same,route⟩ :=
      branchTargetException_handoff_with_record (pcBits s) s step.user.el0 step.user.noAArch32Above.2.2
    let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
    have ctx : Iesb.EntryCtx el before := exceptionEntry_ctx_of_halted s before same step.user
      (haltedAt_of_off step.off) (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme)
      (gb10_no_tme matched) el (undefTarget_levels _ _) (undefTarget_el2 _ _)
    have quiet := catchQuiet_of_off s before step.off same
    simp only [EodCases.eodW, ite_true, Prog.run_test, fault, EodCases.bteCall, Prog.run_call,
      Call.run, Exc.run, route] at ran
    have no := (Iesb.takeException_observed el rec s.regs._PC 0 before ctx quiet).1
    cases h : AArch64_TakeException el rec s.regs._PC 0 before with
    | ok v t => exact False.elim (no v t h)
    | error e t =>
      unfold el at h
      rw [h] at ran
      cases ran
      exact (Cycle.Proof.entry_cut_facts el ctx.el_ne0 rec s.regs._PC 0 before _ ctx quiet h).1

end IsaWitness.Chip.GB10
end
