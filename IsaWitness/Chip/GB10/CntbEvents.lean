/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFinishEvents
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Forms.Sve.Cntb.Finish
public import IsaWitness.Chip.GB10.SveProgAccess
import all IsaWitness.Chip.GB10.SveMemoryTerminal
import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Chip.GB10.SveMemoryRelease
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveLengthTerminal
public import IsaWitness.Chip.GB10.SveMemoryDecode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Chip.GB10.SveCntdAccess
public import IsaWitness.Chip.GB10.SveCntdTrap
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public import IsaWitness.Chip.GB10.SveSeeProfile
public import IsaWitness.Chip.GB10.SvePathProfile
public import IsaWitness.Chip.GB10.SveEodProfile
public import IsaWitness.Chip.GB10.CntbSelectedRelease
import IsaWitness.Std.Forms.Sve.Cntb.Encode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
public import IsaWitness.Chip.GB10.CntbExecuteOutcome
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public import IsaWitness.Std.Forms.Sve.Cntb.Binding
import IsaWitness.Std.Forms.Sve.Cntb.Decode
import all IsaWitness.Chip.GB10.ReleaseSystemOutcome
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.SveAccessProfile
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

open BtiStep

open IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open Cycle Cycle.Proof
theorem gb10_cntb_events {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some cntbKey) (ready : Ready cntb s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.events = s.events ∧ Leak.dataVATraceV3 (Leak.eventDelta s z) = [] := by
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
  have cut : (Forms.Sve.gate bti (EodCases.eodW bti (checkSVE p))).run t = .ok () z := by
    simpa only [p,body,Forms.Sve.gate,testRegs,Prog.run_test,on,en,ite_true] using ran
  obtain ⟨u,_,ev,finishOk⟩ := sve_finish_events p bti t cfg ph enc matched cut
  have eq : z.events = u.events := by
    cases mode : streaming u.regs <;>
      simp only [p,finish,testRegs,Prog.run_test,mode,Bool.false_eq_true,ite_false,ite_true,
        SimdLength.lengthSetup_run,GprResult.run] at finishOk <;>
      cases finishOk <;> exact (frame _ u).2.1
  have h : z.events = s.events := eq.trans ev
  refine ⟨h,?_⟩
  have empty : Leak.eventDelta s z = [] := Leak.eventDelta_of_append (δ := []) (by rw [h,List.append_nil])
  rw [empty]
  rfl

end IsaWitness.Chip.GB10
end
