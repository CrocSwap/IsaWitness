/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCntdRelease
public import IsaWitness.Std.Arch.Kit.SveAccess.Entry
public import IsaWitness.Chip.GB10.VectorDecodeOutcome
import all IsaWitness.Chip.GB10.MsrSystemTrapPhase
import all IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Model.Regime

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open SveAccess SveCount SimdAccess SimdLength Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private abbrev SupportsEl (s : State) (el : BitVec 2) :=
  el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ el = EL3

private theorem cntd_entry_outcome (s : State) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (el : BitVec 2) (possible : SupportsEl s el)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    DecoderOutcome (enterTrap .Exception_SVEAccessTrap 0#25 el).run s := by
  obtain ⟨record, before, kind, noPa, same, handoff⟩ :=
    enterTrap_handoff .Exception_SVEAccessTrap 0#25 el s
  have levels : el = EL1 ∨ el = EL2 ∨ el = EL3 := by
    rcases possible with h | ⟨h, _⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have enabled (at2 : el = EL2) : (el2Enabled s).1 = true := by
    subst el
    rcases possible with h | ⟨_, on⟩ | h
    · exact absurd h (by decide)
    · exact (el2At_eq s cfg).symm ▸ on
    · exact absurd h (by decide)
  obtain ⟨final, entered, ready⟩ := vectorEntry_outcome el record s before same phase encoding matched
    levels enabled (.inl kind) noPa
  exact cycleDecodeOutcome_of_taken (handoff.trans entered) ready

private theorem cntd_sveTrap_outcome (el : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (possible : SupportsEl s el) : DecoderOutcome (sveTrap el).run s := by
  by_cases at1 : el = EL1
  · subst el
    let after := BtiStep.bumpsState (el2Sites s.regs) s
    have same : after.regs = s.regs := BtiStep.bumpsState_regs _ _
    have live := Decode.cycleExecReady_sameRegs (t := after) same phase
    have a64 : ThisInstrA64 after.regs := same.symm ▸ encoding
    have features : MatchesChipFull gb10 after.regs := same.symm ▸ matched
    have setup : ReadyBtiStep.ExecutionConfig after.regs := same.symm ▸ cfg
    let go := fun (enabled : Bool) => if enabled then
      testRegs hcrTge (enterTrap .Exception_SVEAccessTrap 0#25 EL2)
        (enterTrap .Exception_SVEAccessTrap 0#25 EL1)
      else enterTrap .Exception_SVEAccessTrap 0#25 EL1
    have ran : (sveTrap EL1).run s = (go (el2At s.regs)).run after := by
      simp only [sveTrap, routeTrap, ite_true, askEL2_run, go, after]
    cases enabled : el2At s.regs
    · have out : (sveTrap EL1).run s = (enterTrap .Exception_SVEAccessTrap 0#25 EL1).run after :=
        ran.trans (by simp only [go, enabled, Bool.false_eq_true, ite_false])
      exact decoderOutcome_of_eq out (cntd_entry_outcome after live a64 features EL1 (.inl rfl) setup)
    · cases tge : hcrTge s.regs
      · have out : (sveTrap EL1).run s = (enterTrap .Exception_SVEAccessTrap 0#25 EL1).run after :=
          ran.trans (by simp only [go, enabled, ite_true, testRegs, Prog.run_test, same,
            tge, Bool.false_eq_true, ite_false])
        exact decoderOutcome_of_eq out (cntd_entry_outcome after live a64 features EL1 (.inl rfl) setup)
      · have out : (sveTrap EL1).run s = (enterTrap .Exception_SVEAccessTrap 0#25 EL2).run after :=
          ran.trans (by simp only [go, enabled, ite_true, testRegs, Prog.run_test, same, tge])
        exact decoderOutcome_of_eq out
          (cntd_entry_outcome after live a64 features EL2 (.inr (.inl ⟨rfl, same.symm ▸ enabled⟩)) setup)
  · simpa only [sveTrap, routeTrap, at1, ite_false] using
      cntd_entry_outcome s phase encoding matched el possible cfg

private theorem cntd_finish_outcome (x : Forms.Sve.Cntd.Fields) (s : State) (phase : CycleExecReady s) :
    DecoderOutcome (finish x.imm4 x.pattern x.rd).run s := by
  obtain ⟨t, ran, regs⟩ := finish_returns x.imm4 x.pattern x.rd s
  exact cycleDecodeOutcome_of_ok ran (Decode.cycleExecReady_sameRegs regs (cycleExecReady_writeX64 s phase x.rd _))

private theorem cntd_fpTrap_outcome (el : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (possible : SupportsEl s el) : DecoderOutcome (fpTrap el).run s := by
  have possible' : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨
      (el = EL3 ∧ hasEL3 s.regs = true) := by
    rcases possible with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨h, (gb10_core_l1_features matched).2.2.2.1⟩)
  obtain ⟨t, ran, ready⟩ := gb10_fpAccessTrap_outcome el s cfg phase encoding matched possible'
  exact cycleDecodeOutcome_of_taken ((fpTrap_result el s).trans ran) ready


theorem gb10_cntd_execute_outcome (x : Forms.Sve.Cntd.Fields) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (checkSVE (finish x.imm4 x.pattern x.rd)).run s := by
  cases cntd_access_path x s matched with
  | normal t same eq =>
    exact decoderOutcome_of_eq eq (cntd_finish_outcome x t (Decode.cycleExecReady_sameRegs same phase))
  | undef t same eq =>
    exact cycleDecodeOutcome_of_undefined eq (Decode.cycleExecReady_sameRegs same phase)
  | vector t same el possible eq =>
    exact decoderOutcome_of_eq eq (cntd_sveTrap_outcome el t (same.symm ▸ cfg)
      (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ encoding) (same.symm ▸ matched) possible)
  | fp t same el possible eq =>
    exact decoderOutcome_of_eq eq (cntd_fpTrap_outcome el t (same.symm ▸ cfg)
      (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ encoding) (same.symm ▸ matched) possible)

theorem gb10_cntd_outcome {real : Type} [SailReal real] (x : Forms.Sve.Cntd.Fields) (s : State)
    (ready : UserReady Forms.Sve.Cntd.form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Forms.Sve.Cntd.encode x)) s := by
  refine gb10_decoderOutcome_atPrefix (sites := []) x s ready phase latch matched
    (gb10_cntd_dispatch x s ready matched) ?_
  dsimp only
  intro _
  let t := BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Sve.Cntd.form.seeIndex s.regs}
  change DecoderOutcome (Forms.Sve.Cntd.execBody x) t
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := ReadyBtiStep.preparedConfig ready _ []
  have phaseT : CycleExecReady t := cycleExecReady_see s Forms.Sve.Cntd.form.seeIndex phase
  have encoding : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have matchedT : MatchesChipFull gb10 t.regs := matched
  exact decoderOutcome_of_eq (gb10_cntd_exec x t cfg matchedT)
    (gb10_cntd_execute_outcome x t cfg phaseT encoding matchedT)

end IsaWitness.Chip.GB10
end
