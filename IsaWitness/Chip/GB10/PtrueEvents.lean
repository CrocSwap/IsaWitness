/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFinishEvents
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Chip.GB10.SveExactPath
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
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Forms.Sve.Cntb.Elements
import all IsaWitness.Std.Forms.Sve.PredicateCount.Defs
public import IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Fill.Defs
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import IsaWitness.Std.Base.Draw
import all IsaWitness.Chip.GB10.WhileloStageOneEffect
import all IsaWitness.Chip.GB10.SveExactPath
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

private theorem ptrue_finish_events (pd : Fin 16) (vl width : Nat) (pat : BitVec 5) (s z : State)
    (ran : (Ptrue.finish pd vl width pat).run s = .ok () z) : z.events = s.events := by
  let k := lengthSites (streaming s.regs) s.regs
  let a := bumpState 1743 (BtiStep.bumpsState k s)
  let b := bumpState 5414 a
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl width)
  let size := Sail.Int.toNatChecked (Int.ediv width 8)
  let count := Cntb.elements (Int.ediv vl width) pat
  obtain ⟨init,hi⟩ := undef_pure (.bits n) trivial (nextLabel 5414 a) b
  have first : (Ptrue.finish pd vl width pat).run s = (Ptrue.generate pd n lanes size count).run a := by
    cases hs : streaming s.regs <;>
      simp only [Ptrue.finish,testRegs,Prog.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        lengthSetup_run,Prog.run_bump,a,k,n,lanes,size,count]
  rw [first,Ptrue.generate,Prog.run_choose,hi] at ran
  let v := Fill.fill lanes (Ptrue.pbit size count) init
  let r := BtiStep.bumpsState (lengthSites (streaming b.regs) b.regs) b
  have write : (Write.writeP pd v).run b = (Write.storeP pd v).run r := by
    cases hs : streaming b.regs <;>
      simp only [Write.writeP,testRegs,Prog.run_test,hs,ite_true,Bool.false_eq_true,ite_false,
        lengthSetup_run,r]
  change (Write.writeP pd v).run b = _ at ran
  rw [write,Write.storeP,Prog.run_choose] at ran
  obtain ⟨bit,hbit⟩ := undef_pure .bool trivial (nextLabel 514 r) (bumpState 514 r)
  rw [hbit] at ran
  cases ran
  exact (frame _ b).2.1.trans (frame k s).2.1

end IsaWitness.Chip.GB10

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
theorem scalar_no_events {s z : State} (h : z.events = s.events) :
    z.events = s.events ∧ Leak.dataVATraceV3 (Leak.eventDelta s z) = [] := by
  refine ⟨h,?_⟩
  rw [Leak.eventDelta_of_append (s := s) (t := z) (δ := []) (by rw [h,List.append_nil])]
  rfl

theorem gb10_ptrue_events {real : Type} [SailReal real] (q : Query) (s : State)
    (sel : (decoder Empty).select q = some ptrueKey) (ready : Ready ptrue s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (_inv : ExecInvW [] s s) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) s = .ok () z) :
    z.events = s.events ∧ Leak.dataVATraceV3 (Leak.eventDelta s z) = [] := by
  obtain ⟨active,_⟩ := sve_selected_word q ptrue
    (by simp [patterns]) sel ready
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
  obtain ⟨u,_,ev,ok⟩ := length_finish_events k bti t cfg ph enc matched ran
  exact scalar_no_events ((ptrue_finish_events _ _ _ _ u z ok).trans ev)

end IsaWitness.Chip.GB10
end
