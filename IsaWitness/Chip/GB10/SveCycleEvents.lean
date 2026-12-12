/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveWordCycle
public import IsaWitness.Chip.GB10.SveInterruptEvents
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
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

/-- Every selected host cycle returns. A preempted cycle has no data
addresses. Otherwise the ordered address trace comes entirely from the
actual A64 decoder result, even on an exceptional exit. -/
theorem gb10_sve_cycle_events {real : Type} [SailReal real]
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      BttNotReset final.regs ∧ EventsPrefix s final ∧
      ((cycleA64Word s = none ∧ dataVATraceV3 (eventDelta s final) = []) ∨
       (cycleA64Word s = some w ∧ ∃ drawn sF sX, ReachExec s sF sX drawn w ∧
         let z := resultState (__DecodeExecute (real := real) .__A64 w sX)
         EventsPrefix sX z ∧ EventsPrefix z final ∧
         dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z))) := by
  obtain ⟨final,ok,kept,paths⟩ := gb10_sve_word_cycle (real := real) H matched aligned view p hp hit
  rcases paths with ⟨absent,_⟩ | ⟨obs,drawn,sF,sX,reach,_⟩
  · obtain ⟨pre,_,tr⟩ := gb10_sve_interrupt_events H matched aligned view ok absent
    exact ⟨final,ok,kept,pre,.inl ⟨absent,tr⟩⟩
  · obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
    obtain ⟨pre,execution⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
    exact ⟨final,ok,kept,pre,.inr ⟨obs,drawn,sF,sX,reach,execution⟩⟩

end IsaWitness.Chip.GB10
end
