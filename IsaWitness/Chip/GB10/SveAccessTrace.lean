/- SPDX-License-Identifier: Apache-2.0 -/
module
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



private theorem trapEntryReceipt (target : BitVec 2) (record : ExceptionRecord) (s before : State)
    (same : Drive.Same s before) (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (quiet : CatchQuiet s) (matched : MatchesChipFull gb10 s.regs)
    (levels : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (enabled : target = EL2 → (el2Enabled s).1 = true)
    {ex : exception} {z : State}
    (ran : AArch64_TakeException target record s.regs._PC 0 before = .error (.User ex) z) :
    z.regs.PSTATE.EL = target ∧ target ≠ EL0 ∧
    Iesb.Receipt Iesb.entrySub target record s.regs._PC 0 before z := by
  have notZero : target ≠ EL0 := by rcases levels with eq | eq | eq <;> rw [eq] <;> decide
  have has2 := (gb10_core_l1_features matched).2.2.1
  have has3 := (gb10_core_l1_features matched).2.2.2.1
  have available : Regime.haveEL s.regs target = true := by
    rcases levels with eq | eq | eq <;> rw [eq] <;>
      simp [Regime.haveEL, EL0, EL1, EL2, EL3, has2, has3]
  have ctx := exceptionEntry_ctx_of_available s before same user halted
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme) (gb10_no_tme matched)
    target notZero available enabled
  have beforeQuiet : CatchQuiet before := by unfold CatchQuiet at *; rwa [same.1]
  have receipt := ((Iesb.takeException_observed target record s.regs._PC 0 before ctx beforeQuiet).2 ex z ran).2
  refine ⟨?_,notZero,receipt⟩
  obtain ⟨_,_,_,_,_,ps,_⟩ := receipt
  simp only [ps, entryPState, apply_ite ProcState.EL, ite_self]

private theorem vectorReceipt (el : BitVec 2) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (supports : CntdSupportsEl s el) : ∃ z, (sveTrap el).run s = .error (.User (.Error_ExceptionTaken ())) z ∧ SveAccessReceipt s.regs z := by
  have enter (t : State) (same : t.regs = s.regs) (target : BitVec 2) (valid : CntdSupportsEl t target) :
      ∃ z, (enterTrap .Exception_SVEAccessTrap 0#25 target).run t = .error (.User (.Error_ExceptionTaken ())) z ∧ SveAccessReceipt s.regs z := by
    have ⟨levels, enabled⟩ := enabledTarget target t (same.symm ▸ cfg) valid
    have q : CatchQuiet t := by unfold CatchQuiet at *; rwa [same]
    obtain ⟨z,ran⟩ := cntd_enterTrap_taken target t (userCtx_congr user same) (same.symm ▸ halted)
      q (same.symm ▸ encoding) (same.symm ▸ matched) levels enabled
    refine ⟨z,ran,?_⟩
    obtain ⟨record,before,kind,pa,sb,hand⟩ := enterTrap_handoff .Exception_SVEAccessTrap 0#25 target t
    rw [hand] at ran
    obtain ⟨eq,ne,receipt⟩ := trapEntryReceipt target record t before sb (userCtx_congr user same)
      (same.symm ▸ halted) q (same.symm ▸ matched) levels enabled ran
    rw [← same]
    exact ⟨target,record,before,sb.1,.inl kind,pa,ne,eq,ran,receipt⟩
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

private theorem fpReceipt (el : BitVec 2) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (supports : CntdSupportsEl s el) : ∃ z, (fpTrap el).run s = .error (.User (.Error_ExceptionTaken ())) z ∧ SveAccessReceipt s.regs z := by
  have possible : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨
      (el = EL3 ∧ hasEL3 s.regs = true) := by
    rcases supports with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, (gb10_core_l1_features matched).2.2.2.1⟩)
  obtain ⟨final, ran⟩ := gb10_fpAccessTrap_taken el s cfg user halted quiet encoding matched possible
  refine ⟨_,(fpTrap_result el s).trans ran,?_⟩
  obtain ⟨_,before,⟨record,actual,kind,_,pa,rfl⟩,same,route⟩ := fpAccessTrap_handoff el s cfg
  rw [route] at ran
  have supported : CntdSupportsEl s actual := by
    rcases kind with ⟨rfl,on,_⟩ | ⟨rfl,_⟩
    · exact .inr (.inl ⟨rfl,on⟩)
    · exact supports
  obtain ⟨levels,enabled⟩ := enabledTarget actual s cfg supported
  obtain ⟨eq,ne,receipt⟩ := trapEntryReceipt actual record s before same user halted quiet matched levels enabled ran
  refine ⟨actual,record,before,same.1,.inr ?_,pa,ne,eq,ran,receipt⟩
  rcases kind with ⟨target,_,cat⟩ | ⟨_,fp⟩
  · exact .inr ⟨target,cat⟩
  · exact .inl fp

/-- Recover the exact entry receipt from a taken access check, including
the EL2 rerouting case and the original return PC. -/
theorem sve_access_trace (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} {z : State} (ran : (checkSVE .done).run s = .error (.User ex) z)
    (taken : IsExceptionTaken ex = true) :
    ex = .Error_ExceptionTaken () ∧ SveAccessReceipt s.regs z := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have user := step.user
  have halted := haltedAt_of_off step.off
  have quiet : CatchQuiet s := catchQuiet_of_off s s step.off ⟨rfl,rfl,rfl,rfl⟩
  have quietAt (t : State) (same : t.regs = s.regs) : CatchQuiet t := by
    unfold CatchQuiet at *
    rwa [same]
  cases sve_prog_access_path .done s matched with
  | normal t same eq => rw [eq] at ran; cases ran
  | undef t same eq => rw [eq] at ran; cases ran; cases taken
  | vector t same el possible eq =>
    obtain ⟨v,bad,receipt⟩ := vectorReceipt el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible
    rw [eq,bad] at ran
    cases ran
    exact ⟨rfl,same ▸ receipt⟩
  | fp t same el possible eq =>
    obtain ⟨v,bad,receipt⟩ := fpReceipt el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible
    rw [eq,bad] at ran
    cases ran
    exact ⟨rfl,same ▸ receipt⟩
end IsaWitness.Chip.GB10
end
