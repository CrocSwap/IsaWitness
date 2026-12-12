/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGateSaved
import IsaWitness.Chip.GB10.DupTakenBranch
import IsaWitness.Chip.GB10.CntbTakenBranch
import IsaWitness.Chip.GB10.WhileloTakenBranch
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import IsaWitness.Chip.GB10.SveExactPath
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.PtrueSelectedRelease
import IsaWitness.Std.Forms.Sve.Ptrue.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Chip.GB10.SveBodyDecodeOutcome
public import IsaWitness.Chip.GB10.PtrueExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import IsaWitness.Std.Forms.Sve.Ptrue.Binding
import IsaWitness.Std.Forms.Sve.Ptrue.Decode

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false

open Cycle Cycle.Proof RegistryV2
theorem gb10_ptrue_taken_saved {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ptrueKey) (ready : Ready ptrue s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s =
      .error (.User (.Error_ExceptionTaken ())) z) : z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  obtain ⟨active,_⟩ := sve_selected_word q ptrue
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran
  let t := {s with regs := Register.SEE.set ptrue.seeIndex s.regs}
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := v2_see_config ready _
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have ph : CycleExecReady t := cycleExecReady_see s ptrue.seeIndex phase
  let bti := featureAt t.regs .FEAT_BTI
  have out := gb10_ptrue_execute_outcome x bti t cfg ph enc matched
  have route := ((binding x).dispatch real s.regs._PC.toNat s (decide_eq_true ready.seeLt)).trans
    (decode_eq x t bti cfg rfl)
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat (encode x) : SailM Unit) s) := by
    rw [route]
    exact out.2.1
  rw [decodeExecute_eq_of_noSee (encode x) s ((cycleExecReady_iff s).1 phase).1.off clean,route] at ran
  let k := fun vl => finish (destination x) vl (width x) x.pattern
  rcases sve_exact_path k false bti t matched with gate | ⟨_,u,_,_,_,_,cut⟩
  · exact sve_memory_gate_saved bti t cfg ph enc matched (gate.symm.trans ran)
  have bad := cut.symm.trans ran
  obtain ⟨_,_,ok,_⟩ := ptrue_finish_returns (destination x) (SimdLength.lengthAt t.regs).toNat
    (width x) x.pattern u
  dsimp only [k] at bad
  rw [ok] at bad
  cases bad

theorem gb10_cntb_taken_saved {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  let t := {s with regs := Register.SEE.set cntb.seeIndex s.regs}
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  exact sve_gate_saved (featureAt t.regs .FEAT_BTI) t (v2_see_config ready _)
    (cycleExecReady_see s cntb.seeIndex phase) enc matched
    (gb10_cntb_taken_gate q s sel ready phase latch matched z ran)

theorem gb10_whilelo_taken_saved {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some whileloKey) (ready : Ready whilelo s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s =
      .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  let t := {s with regs := Register.SEE.set whilelo.seeIndex s.regs}
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  exact sve_memory_gate_saved (featureAt t.regs .FEAT_BTI) t (v2_see_config ready _)
    (cycleExecReady_see s whilelo.seeIndex phase) enc matched
    (gb10_whilelo_taken_gate q s sel ready phase latch matched z ran)

theorem gb10_dup_taken_saved {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some dupKey) (ready : Ready dup s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (Exception.elrOf z.regs.PSTATE.EL) = s.regs._PC ∧
    z.regs.PSTATE.N = s.regs.PSTATE.N ∧ z.regs.PSTATE.Z = s.regs.PSTATE.Z ∧
    z.regs.PSTATE.C = s.regs.PSTATE.C ∧ z.regs.PSTATE.V = s.regs.PSTATE.V := by
  let t := {s with regs := Register.SEE.set dup.seeIndex s.regs}
  have enc : ThisInstrA64 t.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  exact sve_memory_gate_saved (featureAt t.regs .FEAT_BTI) t (v2_see_config ready _)
    (cycleExecReady_see s dup.seeIndex phase) enc matched
    (gb10_dup_taken_gate q s sel ready phase latch matched z ran)

end IsaWitness.Chip.GB10
end
