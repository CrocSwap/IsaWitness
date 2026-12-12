/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.WhileloStageOnePc
import all IsaWitness.Std.Kit.SimdReg.Defs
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
public import IsaWitness.Chip.GB10.PtrueSelectedRelease
import all IsaWitness.Std.Forms.Sve.Ptrue.Encode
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
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Model.SimdAccess
public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Ptrue IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

open Cycle Cycle.Proof SimdLength
theorem gb10_ptrue_other_dest {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ptrueKey) (ready : Ready ptrue s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    ∀ i : Fin 16, i.val ≠ (q.word.extractLsb' 0 4).toNat →
      z.regs._P[i.val] = s.regs._P[i.val] := by
  intro i hi
  obtain ⟨active,_⟩ := sve_selected_word q ptrue
    (by simp [patterns]) sel ready
  obtain ⟨x,eq⟩ := encode_onto q.word active.2
  rw [← eq] at ran hi
  rw [field_pd] at hi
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
  obtain ⟨u,regs,ok⟩ := sve_length_finish_ok k bti t cfg ph enc matched ran
  obtain ⟨a,_,eqRun,eqRegs,_⟩ := ptrue_finish_returns (destination x) (lengthAt t.regs).toNat
    (width x) x.pattern u
  have eqA : z = a := (EStateM.Result.ok.inj (ok.symm.trans eqRun)).2
  rw [eqA,eqRegs,regs]
  simp only [Forms.Sve.Write.updateP,Vector.getElem_set,destination,Ne.symm hi,ite_false]
  <;> rfl

end IsaWitness.Chip.GB10
end
