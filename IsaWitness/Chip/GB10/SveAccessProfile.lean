/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProgAccess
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

private theorem vectorTaken (el : BitVec 2) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (supports : CntdSupportsEl s el) : ∃ z, (sveTrap el).run s = .error (.User (.Error_ExceptionTaken ())) z := by
  have enter (t : State) (same : t.regs = s.regs) (target : BitVec 2) (valid : CntdSupportsEl t target) :
      ∃ z, (enterTrap .Exception_SVEAccessTrap 0#25 target).run t = .error (.User (.Error_ExceptionTaken ())) z := by
    have ⟨levels, enabled⟩ := enabledTarget target t (same.symm ▸ cfg) valid
    have q : CatchQuiet t := by unfold CatchQuiet at *; rwa [same]
    exact cntd_enterTrap_taken target t (userCtx_congr user same) (same.symm ▸ halted)
      q (same.symm ▸ encoding) (same.symm ▸ matched) levels enabled
  by_cases at1 : el = EL1
  · subst el
    let after := BtiStep.bumpsState (el2Sites s.regs) s
    have same : after.regs = s.regs := BtiStep.bumpsState_regs _ _
    cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs
    all_goals
      first
      | (have go := enter after same EL1 (.inl rfl)
         solve | simpa only [sveTrap, routeTrap, ite_true, askEL2_run, enabled, after, testRegs, Prog.run_test,
           BtiStep.bumpsState_regs, tge, Bool.false_eq_true, ite_false] using go)
      | (have go := enter after same EL2 (.inr (.inl ⟨rfl, same.symm ▸ enabled⟩))
         simpa only [sveTrap, routeTrap, ite_true, askEL2_run, enabled, after, testRegs, Prog.run_test,
           BtiStep.bumpsState_regs, tge] using go)
  · simpa only [sveTrap, routeTrap, at1, ite_false] using enter s rfl el supports

private theorem fpTaken (el : BitVec 2) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (supports : CntdSupportsEl s el) : ∃ z, (fpTrap el).run s = .error (.User (.Error_ExceptionTaken ())) z := by
  have possible : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨
      (el = EL3 ∧ hasEL3 s.regs = true) := by
    rcases supports with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, (gb10_core_l1_features matched).2.2.2.1⟩)
  obtain ⟨final, ran⟩ := gb10_fpAccessTrap_taken el s cfg user halted quiet encoding matched possible
  exact ⟨_,(fpTrap_result el s).trans ran⟩

theorem sve_access_profile (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {z : State} (ran : (checkSVE .done).run s = .error (.User ex) z)
    (kind : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) : z.regs = s.regs := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have user := step.user
  have halted := haltedAt_of_off step.off
  have quiet : CatchQuiet s := catchQuiet_of_off s s step.off ⟨rfl,rfl,rfl,rfl⟩
  have quietAt (t : State) (same : t.regs = s.regs) : CatchQuiet t := by
    unfold CatchQuiet at *
    rwa [same]
  cases sve_prog_access_path .done s matched with
  | normal t same eq => rw [eq] at ran; cases ran
  | undef t same eq => rw [eq] at ran; cases ran; exact same
  | vector t same el possible eq =>
    obtain ⟨v,bad⟩ := vectorTaken el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible
    rw [eq,bad] at ran
    cases ran
    cases kind
  | fp t same el possible eq =>
    obtain ⟨v,bad⟩ := fpTaken el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible
    rw [eq,bad] at ran
    cases ran
    cases kind
end IsaWitness.Chip.GB10
end
