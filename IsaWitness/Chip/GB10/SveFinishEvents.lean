/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbStageOnePc
import all IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveAccessCompare
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
public import IsaWitness.Chip.GB10.SveProgAccess
public import IsaWitness.Chip.GB10.SveCntdOutcome
import all IsaWitness.Chip.GB10.SveCntdOutcome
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
set_option maxHeartbeats 350000

open Forms.Sve

open BtiStep

/-- Compare with a continuation that cannot succeed. A successful gate
must pass its state to the real continuation without any event changes. -/
theorem sve_finish_events (p : Prog) (bti : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs) (mt : MatchesChipFull gb10 s.regs)
    {z : State} (ran : (gate bti (EodCases.eodW bti (checkSVE p))).run s = .ok () z) :
    ∃ u : State, u.regs = s.regs ∧ u.events = s.events ∧ p.run u = .ok () z := by
  have sv : featureAt s.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full mt) (by decide)
  have en : enabled s.regs = true := by simp [enabled,sv]
  have impossible (bad : (EodCases.eodW bti (checkSVE undefinedBody)).run s = .ok () z) : False := by
    have cut : (gate bti (EodCases.eodW bti (checkSVE undefinedBody))).run s = .ok () z := by
      simpa only [gate,testRegs,Prog.run_test,en,ite_true] using bad
    obtain ⟨_,_,hBad⟩ := sve_finish_ok _ bti s cfg phase enc mt cut
    cases hBad
  simp only [gate,testRegs,Prog.run_test,en,ite_true] at ran
  rcases end_compare (checkSVE p) (checkSVE undefinedBody) bti s with h | ⟨left,right⟩
  · exact False.elim (impossible (h.symm.trans ran))
  rcases sve_compare p undefinedBody s mt with h | h
  · exact False.elim (impossible (right.trans (h.symm.trans (left.symm.trans ran))))
  let b := bumpState 1710 s
  let u := bumpsState (hostSites s.regs) b
  let v := bumpsState (el2Sites u.regs) u
  obtain ⟨_,m,_⟩ := frame (hostSites s.regs) b
  obtain ⟨_,m',_⟩ := frame (el2Sites u.regs) u
  exact ⟨v,(bumpsState_regs _ u).trans ((bumpsState_regs _ b).trans (bump_regs _ _)),
    m'.trans m,h.symm.trans (left.symm.trans ran)⟩

theorem length_finish_events (k : Nat → Prog) (bti : Bool) (t : State)
    (cfg : ReadyBtiStep.ExecutionConfig t.regs) (ph : CycleExecReady t) (enc : ThisInstrA64 t.regs)
    (matched : MatchesChipFull gb10 t.regs) {z : State}
    (ran : (Forms.Sve.withVL fun vl => Forms.Sve.gate bti
      (EodCases.eodW bti (checkSVE (k vl)))).run t = .ok () z) :
    ∃ u : State, u.regs = t.regs ∧ u.events = t.events ∧ (k (lengthAt t.regs).toNat).run u = .ok () z := by
  let v := BtiStep.bumpsState (lengthSites (streaming t.regs) t.regs) t
  have same : v.regs = t.regs := BtiStep.bumpsState_regs _ _
  have cut : (Forms.Sve.gate bti (EodCases.eodW bti (checkSVE (k (lengthAt t.regs).toNat)))).run v =
      .ok () z := by
    cases hs : streaming t.regs <;>
      simpa only [v,BtiStep.bumpsState_regs,Forms.Sve.withVL,testRegs,Prog.run_test,hs,Bool.false_eq_true,ite_false,ite_true,
        lengthSetup_run,Prog.run_peek] using ran
  obtain ⟨u,regs,ev,ok⟩ := sve_finish_events _ bti v (same.symm ▸ cfg)
    (Decode.cycleExecReady_sameRegs same ph) (same.symm ▸ enc) (same.symm ▸ matched) cut
  obtain ⟨_,m,_⟩ := frame (lengthSites (streaming t.regs) t.regs) t
  exact ⟨u,regs.trans same,ev.trans m,ok⟩

end IsaWitness.Chip.GB10
end
