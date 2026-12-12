/- SPDX-License-Identifier: Apache-2.0 -/
module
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

private theorem decoded {real : Type} [SailReal real] (s : State)
    (ready : Ready cntb s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 0x0420e3e6#32 : SailM Unit) s = .ok () z) :
    z.regs.gpr[6] = countValue 0#4 31#5 s.regs := by
  let x : Fields := ⟨0#4,31#5,6#5⟩
  have eq : encode x = 0x0420e3e6#32 := by change encode ⟨0#4,31#5,6#5⟩ = _; decide +kernel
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
  have cut : (Forms.Sve.gate bti (EodCases.eodW bti (checkSVE p))).run t = .ok () z := by
    simpa only [p,body,Forms.Sve.gate,testRegs,Prog.run_test,on,en,ite_true] using ran
  obtain ⟨u,same,finishOk⟩ := sve_finish_ok p bti t cfg ph enc matched cut
  obtain ⟨v,hOk,regs⟩ := finish_returns 0#4 31#5 6#5 u
  have sameZ : z = v := (EStateM.Result.ok.inj (finishOk.symm.trans hOk)).2
  rw [sameZ,regs,same]
  simp [Forms.AddSubShift.writeX64]
  <;> rfl

/-- CNTB at either libc site places the count for the initial vector length
in the final X6 register, independent of the concrete mapped fixture. -/
theorem gb10_cntb_stage_one_effect {real : Type} [SailReal real]
    {base : Nat} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some 0x0420e3e6#32)
    (site : s.regs._PC.toNat - base = 0xa1b8c ∨ s.regs._PC.toNat - base = 0xa1c8c)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    final.regs.gpr[6] = countValue 0#4 31#5 s.regs := by
  obtain ⟨_,_,_,_,reach,_,t,_,hDec,_,_,_,gpr,_⟩ :=
    gb10_sve_stage_one_frame (base := base) (k := cntbKey) H matched aligned view
      (by
        rcases site with a | a <;> rw [a]
        · exact List.mem_cons_self ..
        · iterate 7 apply List.mem_cons_of_mem
          exact List.mem_cons_self ..) ok user
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,_,_,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready cntb (by decide +kernel) rfl H reach
  rw [gpr,decoded _ ready phase inv.1.1.2.1.2 (sve_fetch_match H reach matched) t hDec]
  unfold countValue
  rw [SveFetchExample.length_frame H reach]

end IsaWitness.Chip.GB10
end
