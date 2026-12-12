/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbStageOnePc
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Chip.GB10.SveCntdOutcome
import all IsaWitness.Chip.GB10.ReleaseFpEntryOutcome
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.WhileloSelectedRelease
import IsaWitness.Std.Forms.Sve.Whilelo.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.WhileloExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Whilelo.Binding
import IsaWitness.Std.Forms.Sve.Whilelo.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Base.Run.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

open Cycle Cycle.Proof SimdLength
private theorem sve_length_finish_ok (k : Nat → Prog) (bti : Bool) (t : State)
    (cfg : ReadyBtiStep.ExecutionConfig t.regs) (ph : CycleExecReady t) (enc : ThisInstrA64 t.regs)
    (matched : MatchesChipFull gb10 t.regs) {z : State}
    (ran : (Forms.Sve.withVL fun vl => Forms.Sve.gate bti
      (EodCases.eodW bti (checkSVE (k vl)))).run t = .ok () z) :
    ∃ u : State, u.regs = t.regs ∧ (k (lengthAt t.regs).toNat).run u = .ok () z := by
  let v := BtiStep.bumpsState (lengthSites (streaming t.regs) t.regs) t
  have same : v.regs = t.regs := BtiStep.bumpsState_regs _ _
  have cut : (Forms.Sve.gate bti (EodCases.eodW bti (checkSVE (k (lengthAt t.regs).toNat)))).run v =
      .ok () z := by
    cases hs : streaming t.regs <;>
      simpa only [v,BtiStep.bumpsState_regs,Forms.Sve.withVL,testRegs,Prog.run_test,hs,Bool.false_eq_true,ite_false,ite_true,
        lengthSetup_run,Prog.run_peek] using ran
  obtain ⟨u,regs,ok⟩ := sve_finish_ok _ bti v (same.symm ▸ cfg)
    (Decode.cycleExecReady_sameRegs same ph) (same.symm ▸ enc) (same.symm ▸ matched) cut
  exact ⟨u,regs.trans same,ok⟩

theorem gb10_whilelo_stage_one_pc {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some whileloKey) (ready : Ready whilelo s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.regs._PC = s.regs._PC ∧ z.regs.__BranchTaken = s.regs.__BranchTaken ∧ ThisInstrA64 z.regs := by
  obtain ⟨active,_⟩ := sve_selected_word q whilelo
    (List.mem_cons_self ..) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set whilelo.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s whilelo.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_whilelo_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  let k := fun vl => finish (destination x) vl (width x) (rsize x) x.rn x.rm
  obtain ⟨u,regs,ok⟩ := sve_length_finish_ok k bti t cfg ph enc matched ran
  obtain ⟨a,_,_,eqRun,eqRegs,_⟩ := whilelo_finish_returns (destination x) (lengthAt t.regs).toNat
    (width x) (rsize x) x.rn x.rm u
  have eqA : z = a := (EStateM.Result.ok.inj (ok.symm.trans eqRun)).2
  rw [eqA,eqRegs,regs,thisInstrA64_iff]
  exact ⟨rfl,rfl,(thisInstrA64_iff (r := t.regs)).mp enc⟩

end IsaWitness.Chip.GB10
end
