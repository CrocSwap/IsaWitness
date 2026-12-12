/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGateEvents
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

import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.SveMemoryAccessTrace
public import IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Chip.GB10.SveStageOneIff
public import IsaWitness.Chip.GB10.SveObservedNone
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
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

public import IsaWitness.Chip.GB10.SveGateMem
public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open Cycle Cycle.Proof
theorem gb10_cntb_access_quiet {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User ex) z) :
    Leak.dataVATraceV3 (Leak.eventDelta s z) = [] := by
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
  refine (sve_gate_events bti t cfg ph enc matched (ex := ex) (z := z) ?_).2.2
  simp only [Forms.Sve.gate,testRegs,Prog.run_test,en,ite_true]
  have cut : (EodCases.eodW bti (checkSVE p)).run t = .error (.User ex) z := by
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

end IsaWitness.Chip.GB10
end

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
theorem gb10_whilelo_access_quiet {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some whileloKey) (ready : Ready whilelo s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s =
      .error (.User ex) z) :
    Leak.dataVATraceV3 (Leak.eventDelta s z) = [] := by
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
  rcases sve_exact_path k false bti t matched with gate | ⟨_,u,_,_,_,_,cut⟩
  · exact (sve_length_gate_events bti t cfg ph enc matched (gate.symm.trans ran)).2.2
  · obtain ⟨a,_,_,eqRun,_⟩ := whilelo_finish_returns (destination x) (lengthAt t.regs).toNat
      (width x) (rsize x) x.rn x.rm u
    cases eqRun.symm.trans (cut.symm.trans ran)

end IsaWitness.Chip.GB10
end
