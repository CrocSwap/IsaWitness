/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveUndefinedEvents
public import IsaWitness.Chip.GB10.SveLateEvents
public import IsaWitness.Chip.GB10.SveTakenReady
public import IsaWitness.Chip.GB10.SveStageOneOutcome
public import IsaWitness.Std.UserView.Leak.DecodeExecuteA64EventsPrefix
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxRecDepth 16000

/-- The complete cycle reports exactly the decoder's ordered data addresses.
This includes successful retirement, a taken fault and undefined entry. -/
theorem gb10_sve_observed_events {real : Type} [SailReal real]
    {s sF sX final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (H : SveFetchHyp s c acc)
    (reach : ReachExec s sF sX drawn w) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let z := resultState (__DecodeExecute (real := real) .__A64 w sX)
    EventsPrefix s final ∧ EventsPrefix sX z ∧ EventsPrefix z final ∧
    dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) := by
  intro z
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨pre,left⟩ := sve_reach_events H reach host aligned view
  have body : EventsPrefix sX z := decodeExecuteA64_eventsPrefix (real := real) w sX
  suffices EventsPrefix z final ∧ dataVATraceV3 (eventDelta z final) = [] by
    obtain ⟨post,right⟩ := this
    refine ⟨(pre.trans body).trans post,body,post,?_⟩
    rw [(pre.trans body).eventDelta_append post,pre.eventDelta_append body,
      dataVATraceV3_append,dataVATraceV3_append,left,right,List.append_nil,List.nil_append]
  obtain ⟨t,actual,result⟩ := gb10_sve_top_outcome (real := real) H reach mem q eq matched
  rw [ok] at actual
  cases actual
  unfold z
  rcases result with ⟨u,v,dec,pmu,done⟩ | ⟨ex,u,dec,path⟩
  · have ready := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
    rw [dec,cycleOutcomeReady_ok_iff] at ready
    rw [dec]
    obtain ⟨post,_,right⟩ := noDataV3_of_events_eq (retire_events ready.1 pmu done)
    exact ⟨post,right⟩
  rw [dec]
  rcases path with ⟨taken,done⟩ | ⟨rfl,entry⟩
  · have exEq : ex = .Error_ExceptionTaken () := by cases ex <;> first | rfl | contradiction
    subst ex
    exact sve_taken_events (sve_taken_ready H reach q eq matched dec) done
  · exact gb10_sve_undefined_events H reach mem q eq matched dec entry

end IsaWitness.Chip.GB10
end
