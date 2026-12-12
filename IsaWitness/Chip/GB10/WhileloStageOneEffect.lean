/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFinishFrame
public import IsaWitness.Chip.GB10.WhileloFinishCompare
import all IsaWitness.Chip.GB10.SveExactPath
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
private theorem length_finish_frame (k : Nat → Prog) (bti : Bool) (t : State)
    (cfg : ReadyBtiStep.ExecutionConfig t.regs) (ph : CycleExecReady t) (enc : ThisInstrA64 t.regs)
    (matched : MatchesChipFull gb10 t.regs) {z : State}
    (ran : (Forms.Sve.withVL fun vl => Forms.Sve.gate bti
      (EodCases.eodW bti (checkSVE (k vl)))).run t = .ok () z) :
    ∃ u : State, u.regs = t.regs ∧ u.mem = t.mem ∧ u.tags = t.tags ∧ (k (lengthAt t.regs).toNat).run u = .ok () z := by
  let v := BtiStep.bumpsState (lengthSites (streaming t.regs) t.regs) t
  have same : v.regs = t.regs := BtiStep.bumpsState_regs _ _
  have cut : (Forms.Sve.gate bti (EodCases.eodW bti (checkSVE (k (lengthAt t.regs).toNat)))).run v =
      .ok () z := by
    cases hs : streaming t.regs <;>
      simpa only [v,BtiStep.bumpsState_regs,Forms.Sve.withVL,testRegs,Prog.run_test,hs,Bool.false_eq_true,ite_false,ite_true,
        lengthSetup_run,Prog.run_peek] using ran
  obtain ⟨u,regs,mem,tags,ok⟩ := sve_finish_frame _ bti v (same.symm ▸ cfg)
    (Decode.cycleExecReady_sameRegs same ph) (same.symm ▸ enc) (same.symm ▸ matched) cut
  obtain ⟨m,_,g⟩ := frame (lengthSites (streaming t.regs) t.regs) t
  exact ⟨u,regs.trans same,mem.trans m,tags.trans g,ok⟩

/-- Byte WHILELO with X operands. The lane offset is added in Nat,
so a 64-bit wrap cannot restart the active prefix. -/
theorem gb10_whilelo_stage_one_effect {real : Type} [SailReal real]
    (rn rm : BitVec 5) (pd : BitVec 4) (s : State)
    (ready : Ready whilelo s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 (encode ⟨0,rm,1,rn,pd⟩) : SailM Unit) s = .ok () z) :
    let i := destination ⟨0,rm,1,rn,pd⟩
    let n := (lengthAt s.regs).toNat / 8
    (∃ value, z.regs = Forms.Sve.Write.updateP i value
      (Forms.AddSubImm.setNZCV (flags (Sail.BitVec.castWidth (Ones (n := n)))
        (generate n 1 (operand 64 rn s.regs) (operand 64 rm s.regs) (0 : BitVec n)) 8) (Register.SEE.set whilelo.seeIndex s.regs))) ∧
    z.mem = s.mem ∧ z.tags = s.tags ∧
    ∀ j : Nat, j < (lengthAt s.regs).toNat / 8 → j < 256 →
      z.regs._P[i].getLsbD j =
        decide ((operand 64 rn s.regs).toNat + j < (operand 64 rm s.regs).toNat) := by
  let x : Fields := ⟨0,rm,1,rn,pd⟩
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
  obtain ⟨u,regs,mem,tags,ok⟩ := length_finish_frame k bti t cfg ph enc matched ran
  obtain ⟨changed,hm,hg,low⟩ := WhileloBits.finish_compare (destination x) (lengthAt t.regs).toNat rn rm u z ok
  rw [regs] at changed low
  exact ⟨changed,hm.trans mem,hg.trans tags,low⟩

end IsaWitness.Chip.GB10
end
