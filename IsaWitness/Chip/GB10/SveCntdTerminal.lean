/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- Exact terminal classifications and branch-state preservation for a CNTD execute phase. -/
abbrev CntdTerminal (action : SailM Unit) (s : State) : Prop :=
  (NoME action s ∧ NoSee (action s)) ∧ KeepsBtt action s

theorem CntdTerminal.transfer {a b : SailM Unit} {s t : State}
    (same : t.regs = s.regs) (eq : a s = b t) (term : CntdTerminal b t) : CntdTerminal a s := by
  refine ⟨outcomes_of_eq eq term.1, ?_⟩
  intro valid
  rw [eq]
  exact term.2 (same.symm ▸ valid)

private theorem terminalUser {a : SailM Unit} {s t : State} {err : exception}
    (eq : a s = .error (.User err) t) (noSee : NoSee (.error (.User err) t : EStateM.Result (Sail.Error exception) State Unit))
    (keeps : KeepsBtt a s) : CntdTerminal a s := by
  refine ⟨⟨noME_iff.2 ?_, ?_⟩, keeps⟩
  · intro e u ran
    rw [eq] at ran
    cases ran
    exact ⟨err, rfl⟩
  · rw [eq]
    exact noSee

private theorem enabledTarget (el : BitVec 2) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (supports : CntdSupportsEl s el) :
    (el = EL1 ∨ el = EL2 ∨ el = EL3) ∧ (el = EL2 → (el2Enabled s).1 = true) := by
  constructor
  · rcases supports with h | ⟨h, _⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · intro h
    subst el
    rcases supports with n | ⟨_, on⟩ | n
    · exact absurd n (by decide)
    · exact (el2At_eq s cfg).symm ▸ on
    · exact absurd n (by decide)

private theorem vectorTerminal (el : BitVec 2) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (supports : CntdSupportsEl s el) : CntdTerminal (sveTrap el).run s := by
  have enter (t : State) (same : t.regs = s.regs) (target : BitVec 2) (valid : CntdSupportsEl t target) :
      CntdTerminal (enterTrap .Exception_SVEAccessTrap 0#25 target).run t := by
    have ⟨levels, enabled⟩ := enabledTarget target t (same.symm ▸ cfg) valid
    have q : CatchQuiet t := by unfold CatchQuiet at *; rwa [same]
    obtain ⟨final, ran⟩ := cntd_enterTrap_taken target t (userCtx_congr user same) (same.symm ▸ halted)
      q (same.symm ▸ encoding) (same.symm ▸ matched) levels enabled
    exact terminalUser ran (by rfl) (cntd_enterTrap_btt target t (same.symm ▸ cfg.aarch64))
  by_cases at1 : el = EL1
  · subst el
    let after := BtiStep.bumpsState (el2Sites s.regs) s
    have same : after.regs = s.regs := BtiStep.bumpsState_regs _ _
    cases enabled : el2At s.regs <;> cases tge : hcrTge s.regs
    all_goals
      first
      | (refine CntdTerminal.transfer same ?_ (enter after same EL1 (.inl rfl))
         solve | simp only [sveTrap, routeTrap, ite_true, askEL2_run, enabled, after, testRegs, Prog.run_test,
           BtiStep.bumpsState_regs, tge, Bool.false_eq_true, ite_false])
      | (refine CntdTerminal.transfer same ?_ (enter after same EL2 (.inr (.inl ⟨rfl, same.symm ▸ enabled⟩)))
         simp only [sveTrap, routeTrap, ite_true, askEL2_run, enabled, after, testRegs, Prog.run_test,
           BtiStep.bumpsState_regs, tge])
  · simpa only [sveTrap, routeTrap, at1, ite_false] using enter s rfl el supports

private theorem fpTerminal (el : BitVec 2) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (supports : CntdSupportsEl s el) : CntdTerminal (fpTrap el).run s := by
  have possible : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨
      (el = EL3 ∧ hasEL3 s.regs = true) := by
    rcases supports with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, (gb10_core_l1_features matched).2.2.2.1⟩)
  obtain ⟨final, ran⟩ := gb10_fpAccessTrap_taken el s cfg user halted quiet encoding matched possible
  refine terminalUser ((fpTrap_result el s).trans ran) (by rfl) ?_
  intro valid
  rw [fpTrap_result]
  exact keepsBtt_of_a64EL0OK
    (KAAuto.ArmFull.Functions.AArch64_AdvSIMDFPAccessTrap el s ⟨cfg.el0, valid⟩ cfg.aarch64) valid

private theorem finishTerminal (x : Forms.Sve.Cntd.Fields) (s : State) :
    CntdTerminal (finish x.imm4 x.pattern x.rd).run s := by
  obtain ⟨t, ran, regs⟩ := finish_returns x.imm4 x.pattern x.rd s
  refine ⟨⟨noME_of_ok ran, ?_⟩, ?_⟩
  · rw [ran]
    trivial
  · intro valid
    rw [ran]
    change BttNotReset t.regs
    rw [regs]
    unfold BttNotReset Forms.AddSubShift.writeX64
    split <;> exact valid

theorem cntd_execute_terminal (x : Forms.Sve.Cntd.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) : CntdTerminal (checkSVE (finish x.imm4 x.pattern x.rd)).run s := by
  have quietAt (t : State) (same : t.regs = s.regs) : CatchQuiet t := by
    unfold CatchQuiet at *
    rwa [same]
  cases cntd_access_path x s matched with
  | normal t same eq => exact CntdTerminal.transfer same eq (finishTerminal x t)
  | undef t same eq =>
    refine terminalUser eq (by rfl) ?_
    intro valid
    rw [eq]
    exact same.symm ▸ valid
  | vector t same el possible eq =>
    exact CntdTerminal.transfer same eq (vectorTerminal el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible)
  | fp t same el possible eq =>
    exact CntdTerminal.transfer same eq (fpTerminal el t (same.symm ▸ cfg) (userCtx_congr user same)
      (same.symm ▸ halted) (quietAt t same) (same.symm ▸ encoding) (same.symm ▸ matched) possible)

end IsaWitness.Chip.GB10
end
