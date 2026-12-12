/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGateEnd
public import IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.DupSelectedRelease
import IsaWitness.Std.Forms.Sve.Dup.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.DupExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Dup.Binding
import IsaWitness.Std.Forms.Sve.Dup.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Base.Run.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Dup IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxRecDepth 14000

open Cycle Cycle.Proof
theorem gb10_dup_taken_gate {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some dupKey) (ready : Ready dup s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z)
    : let t := {s with regs := Register.SEE.set dup.seeIndex s.regs}
      let bti := featureAt t.regs .FEAT_BTI
      (Forms.Sve.withVL fun _ => Forms.Sve.gate bti (EodCases.eodW bti (checkSVE .done))).run t =
        .error (.User (.Error_ExceptionTaken ())) z := by
  obtain ⟨active,_⟩ := sve_selected_word q dup
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set dup.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s dup.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_dup_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  let k := fun vl => finish (destination x) vl (width x) x.rn
  rcases sve_exact_path k false bti t matched with cut | ⟨_,u,_,_,_,_,cut⟩
  · exact cut.symm.trans ran
  have bad := cut.symm.trans ran
  obtain ⟨_,_,ok,_⟩ := dup_finish_returns (destination x) (SimdLength.lengthAt t.regs).toNat (width x) x.rn u
  dsimp only [k] at bad
  rw [ok] at bad
  cases bad

theorem gb10_dup_taken_branch {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some dupKey) (ready : Ready dup s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.__BranchTaken = true := by
  let t := {s with regs := Register.SEE.set dup.seeIndex s.regs}
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  exact sve_memory_gate_branch (featureAt t.regs .FEAT_BTI) t (v2_see_config ready _)
    (cycleExecReady_see s dup.seeIndex phase) enc matched
    (gb10_dup_taken_gate q s sel ready phase latch matched z ran)

end IsaWitness.Chip.GB10
end
