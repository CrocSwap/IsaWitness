/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFinishFrame
import all IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
public import IsaWitness.Std.Forms.Sve.Cntb.Encode
public import IsaWitness.Chip.GB10.CntbStageOnePc
public import IsaWitness.Chip.GB10.SveStageOneFrame
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Cntb.Finish
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import IsaWitness.Std.Forms.Sve.Cntb.Decode
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open BtiStep
open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open Cycle Cycle.Proof IsaWitness.Std.Translate
open SimdLength
private theorem finish_preserves (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State) :
    ∃ t, (finish imm4 pattern rd).run s = .ok () t ∧
      t.regs = Forms.AddSubShift.writeX64 rd (countValue imm4 pattern s.regs) s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  let stream := streaming s.regs
  let after := BtiStep.bumpsState [1743] (BtiStep.bumpsState (lengthSites stream s.regs) s)
  have same : after.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans (BtiStep.bumpsState_regs _ _)
  let value := countValue imm4 pattern after.regs
  let final := {after with regs := Forms.AddSubShift.writeX64 rd value after.regs}
  obtain ⟨m,_,g⟩ := frame (lengthSites stream s.regs) s
  refine ⟨final, ?_, by simp only [final, value, same],m,g⟩
  cases mode : streaming s.regs <;>
    simp only [finish, testRegs, Prog.run_test, mode, Bool.false_eq_true, ite_false, ite_true,
      lengthSetup_run, GprResult.run, stream, after, value, final, BtiStep.bumpsState_regs]

/-- Successful CNTB only changes its selected general register after the SEE
write. In particular, the transfer changes neither memory nor tags. -/
theorem gb10_cntb_stage_one_frame {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : Ready cntb s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s = .ok () z) :
    z.regs = Forms.AddSubShift.writeX64 x.rd (countValue x.imm4 x.pattern s.regs)
        (Register.SEE.set cntb.seeIndex s.regs) ∧
      z.mem = s.mem ∧ z.tags = s.tags := by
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
  have cut : (Forms.Sve.gate bti (EodCases.eodW bti (checkSVE p))).run t = .ok () z := by
    simpa only [p,body,Forms.Sve.gate,testRegs,Prog.run_test,on,en,ite_true] using ran
  obtain ⟨u,same,um,ug,finishOk⟩ := sve_finish_frame p bti t cfg ph enc matched cut
  obtain ⟨v,hOk,regs,vm,vg⟩ := finish_preserves x.imm4 x.pattern x.rd u
  have sameZ : z = v := (EStateM.Result.ok.inj (finishOk.symm.trans hOk)).2
  rw [sameZ,regs,same]
  exact ⟨rfl,vm.trans um,vg.trans ug⟩

end IsaWitness.Chip.GB10
end
