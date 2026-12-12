/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRetireEvents
public import IsaWitness.Chip.GB10.SveStageOneOutcome
public import IsaWitness.Chip.GB10.SveFetchRelease
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.Chip IsaWitness.Std.UserView.Decode IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.RegistryV2
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- On successful decoding, only execution contributes data addresses. -/
public theorem gb10_sve_success_events {real : Type} [SailReal real]
    {s sF sX z : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (H : SveFetchHyp s c acc)
    (reach : ReachExec s sF sX drawn w) (q : Query) (eq : q.word = w)
    (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () z)
    (body : EventsPrefix sX z) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      EventsPrefix s final ∧ dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) := by
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  have ready := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [dec,cycleOutcomeReady_ok_iff] at ready
  obtain ⟨final,ok,result⟩ := gb10_sve_top_outcome (real := real) H reach mem q eq matched
  refine ⟨final,ok,?_⟩
  rcases result with ⟨_,_,ran,pmu,done⟩ | ⟨_,_,ran,_⟩
  · rw [dec] at ran
    cases ran
    exact sve_retire_events H reach host aligned view body ready.1 pmu done
  · rw [dec] at ran
    cases ran

end IsaWitness.Chip.GB10
