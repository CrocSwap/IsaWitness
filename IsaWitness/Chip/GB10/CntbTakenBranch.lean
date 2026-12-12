/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveGateBranch
public import IsaWitness.Chip.GB10.SveMemoryAccessTrace
import all IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Chip.GB10.SveEodLevel
public import IsaWitness.Chip.GB10.SveTrapLevel
public import IsaWitness.Chip.GB10.SveMemoryError
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.CntbSelectedRelease
import IsaWitness.Std.Forms.Sve.Cntb.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.CntbExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Cntb.Binding
import IsaWitness.Std.Forms.Sve.Cntb.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Base.Run.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open Cycle Cycle.Proof
theorem gb10_cntb_taken_gate {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z) :
    let t := {s with regs := Register.SEE.set cntb.seeIndex s.regs}
    let bti := featureAt t.regs .FEAT_BTI
    (Forms.Sve.gate bti (EodCases.eodW bti (checkSVE .done))).run t =
      .error (.User (.Error_ExceptionTaken ())) z := by
  obtain ⟨active,_⟩ := sve_selected_word q cntb
    (List.mem_cons_of_mem _ (List.mem_cons_self ..)) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set cntb.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s cntb.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_cntb_body_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  have sv : featureAt t.regs .FEAT_SVE = true :=
    featureAt_of_commonFeature (matchesChip_of_full (show MatchesChipFull gb10 t.regs from matched)) (by decide)
  have on : available t.regs = true := by simp [available,sv]
  have en : Forms.Sve.enabled t.regs = true := by simp [Forms.Sve.enabled,sv]
  let p := finish x.imm4 x.pattern x.rd
  change (Forms.Sve.gate bti (EodCases.eodW bti (checkSVE .done))).run t = _
  simp only [Forms.Sve.gate,testRegs,Prog.run_test,en,ite_true]
  have cut : (EodCases.eodW bti (checkSVE p)).run t = .error (.User (.Error_ExceptionTaken ())) z := by
    simpa only [p,body,testRegs,Prog.run_test,on,ite_true] using ran
  rcases end_compare (checkSVE p) (checkSVE .done) bti t with same | ⟨left,right⟩
  · exact same.symm.trans cut
  rw [left] at cut
  rw [right]
  rcases sve_compare p .done t matched with same | good
  · exact same.symm.trans cut
  rw [good] at cut
  dsimp only [p] at cut
  generalize BtiStep.bumpsState _ _ = u at cut
  obtain ⟨_,ok,_⟩ := cntb_finish_returns x u
  rw [ok] at cut
  cases cut

theorem gb10_cntb_taken_branch {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.__BranchTaken = true := by
  let t := {s with regs := Register.SEE.set cntb.seeIndex s.regs}
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  exact sve_gate_branch (featureAt t.regs .FEAT_BTI) t (v2_see_config ready _)
    (cycleExecReady_see s cntb.seeIndex phase) enc matched
    (gb10_cntb_taken_gate q s sel ready phase latch matched z ran)

end IsaWitness.Chip.GB10
end
