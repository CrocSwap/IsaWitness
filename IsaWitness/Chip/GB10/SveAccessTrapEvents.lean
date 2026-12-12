/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveTrapEntryEvents
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryEvents
import all IsaWitness.Chip.GB10.SveAccessTrace
import all IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Chip.GB10.SveAccessEventPath
public import IsaWitness.Chip.GB10.SveTrapLevel
public import IsaWitness.Chip.GB10.SveAccessReceipt
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.ReadyBtiStep
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000



private theorem vectorEvents (el : BitVec 2) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (supports : CntdSupportsEl s el) : ∃ z, (sveTrap el).run s = .error (.User (.Error_ExceptionTaken ())) z ∧ z.events = s.events := by
  have enter (t : State) (same : t.regs = s.regs) (logEq : t.events = s.events) (target : BitVec 2) (valid : CntdSupportsEl t target) :
      ∃ z, (enterTrap .Exception_SVEAccessTrap 0#25 target).run t = .error (.User (.Error_ExceptionTaken ())) z ∧ z.events = s.events := by
    have ⟨levels, enabled⟩ := enabledTarget target t (same.symm ▸ cfg) valid
    have q : CatchQuiet t := by unfold CatchQuiet at *; rwa [same]
    obtain ⟨z,ran⟩ := cntd_enterTrap_taken target t (userCtx_congr user same) (same.symm ▸ halted)
      q (same.symm ▸ encoding) (same.symm ▸ matched) levels enabled
    refine ⟨z,ran,?_⟩
    obtain ⟨record,before,kind,pa,sb,hand⟩ := enterTrap_handoff .Exception_SVEAccessTrap 0#25 target t
    rw [hand] at ran
    have he := trapEntryEvents target record t before sb (userCtx_congr user same)
      (same.symm ▸ halted) q (same.symm ▸ matched) levels enabled ran
    exact he.trans logEq
  by_cases at1 : el = EL1
  · subst el
    let after := BtiStep.bumpsState (el2Sites s.regs) s
    have same : after.regs = s.regs := BtiStep.bumpsState_regs _ _
    cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs
    all_goals
      first
      | (have go := enter after same (frame (el2Sites s.regs) s).2.1 EL1 (.inl rfl)
         solve | simpa only [sveTrap, routeTrap, ite_true, askEL2_run, enabled, after, testRegs, Prog.run_test,
           BtiStep.bumpsState_regs, tge, Bool.false_eq_true, ite_false] using go)
      | (have go := enter after same (frame (el2Sites s.regs) s).2.1 EL2 (.inr (.inl ⟨rfl, same.symm ▸ enabled⟩))
         simpa only [sveTrap, routeTrap, ite_true, askEL2_run, enabled, after, testRegs, Prog.run_test,
           BtiStep.bumpsState_regs, tge] using go)
  · simpa only [sveTrap, routeTrap, at1, ite_false] using enter s rfl rfl el supports

/-- A failing access check preserves the event log across every trap route. -/
theorem sve_access_events (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {z : State} (ran : (checkSVE .done).run s = .error (.User ex) z)
    : z.events = s.events := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have user := step.user
  have halted := haltedAt_of_off step.off
  have quiet : CatchQuiet s := catchQuiet_of_off s s step.off ⟨rfl,rfl,rfl,rfl⟩
  have quietAt (t : State) (same : t.regs = s.regs) : CatchQuiet t := by
    unfold CatchQuiet at *
    rwa [same]
  cases sve_event_access_path .done s matched with
  | normal t same logEq eq => rw [eq] at ran; cases ran
  | undef t same logEq eq => rw [eq] at ran; cases ran; exact logEq
  | vector t same logEq el possible eq =>
    obtain ⟨v,bad,receipt⟩ := vectorEvents el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible
    rw [eq,bad] at ran
    cases ran
    exact receipt.trans logEq
  | fp t same logEq el possible eq =>
    obtain ⟨v,bad,receipt⟩ := fpEvents el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible
    rw [eq,bad] at ran
    cases ran
    exact receipt.trans logEq
end IsaWitness.Chip.GB10
end
