/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem access_terminal (x : Prog) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (normal : ∀ t : State, t.regs = s.regs → CntdTerminal x.run t) : CntdTerminal (checkSVE x).run s := by
  have quietAt (t : State) (same : t.regs = s.regs) : CatchQuiet t := by
    unfold CatchQuiet at *
    rwa [same]
  cases sve_prog_access_path x s matched with
  | normal t same eq => exact CntdTerminal.transfer same eq (normal t same)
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

open Forms.Sve
theorem sve_memory_terminal (k : Nat → Prog) (invalid : Bool) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (normal : invalid = false → ∀ t : State, t.regs = s.regs → CycleExecReady t →
      ∃ u, (k (lengthAt s.regs).toNat).run t = .ok () u ∧ CycleExecReady u) :
    let bti := featureAt s.regs .FEAT_BTI
    CntdTerminal (withVL fun vl => gate bti (EodCases.eodW bti
      (if invalid then undefinedBody else checkSVE (k vl)))).run s := by
  have step := ((cycleExecReady_iff s).1 phase).1
  have user := step.user
  have halted := haltedAt_of_off step.off
  have quiet : CatchQuiet s := catchQuiet_of_off s s step.off ⟨rfl,rfl,rfl,rfl⟩
  have valid := step.btt
  intro bti
  let t := BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have m : MatchesChipFull gb10 t.regs := same.symm ▸ matched
  have sve : featureAt t.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full m) (by decide)
  have on : enabled t.regs = true := by simp [enabled, sve]
  have u := userCtx_congr user same
  have h : haltedAt t.regs = false := same.symm ▸ halted
  have q : CatchQuiet t := by unfold CatchQuiet at *; rwa [same]
  have enc : ThisInstrA64 t.regs := same.symm ▸ encoding
  have taken : TakenBtiEdge t := by
    apply (takenBtiEdge_iff t).2
    intro _ _
    obtain ⟨after, ran⟩ := gb10_branchTargetException_taken (pcBits t) t u h q enc m
    exact ⟨_, _, ran, rfl⟩
  have hb : featureAt t.regs .FEAT_BTI = bti := by rw [same]
  let vl := (lengthAt s.regs).toNat
  let p := if invalid then undefinedBody else checkSVE (k vl)
  have term : CntdTerminal p.run t := by
    dsimp only [p]
    cases hi : invalid
    · apply access_terminal (k vl) t (same.symm ▸ cfg) u h q enc m
      intro v regs
      have vs := regs.trans same
      obtain ⟨z, ran, ph⟩ := normal hi v vs (Decode.cycleExecReady_sameRegs vs phase)
      refine ⟨⟨noME_of_ok ran, ?_⟩, ?_⟩
      · rw [ran]; trivial
      · intro _
        rw [ran]
        exact ((cycleExecReady_iff z).1 ph).1.btt
    · exact terminalUser (t := t) (err := .Error_Undefined ()) rfl rfl (fun h => h)
  have h0 : AtEL0 t := ⟨u.el0, same.symm ▸ valid⟩
  have eod : CntdTerminal (EodCases.eodW bti p).run t :=
    ⟨eodProgram_noME _ _ t hb taken (fun _ => term.1),
     (eodProgram_keepsBtt bti _ t hb taken h0 u.aarch64 (fun _ => ⟨term.2,term.1.2⟩)).1⟩
  apply CntdTerminal.transfer same _ eod
  have en : enabled s.regs = true := same ▸ on
  cases hs : streaming s.regs <;>
    simp only [p, vl, t, withVL, testRegs, gate, Prog.run_test, hs, Bool.false_eq_true,
      ite_false, ite_true, lengthSetup_run, Prog.run_peek, BtiStep.bumpsState_regs, en]

end IsaWitness.Chip.GB10
end
