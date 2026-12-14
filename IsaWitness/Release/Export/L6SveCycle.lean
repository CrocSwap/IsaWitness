/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SveFetch
public import IsaWitness.Release.Export.L6SveInterrupt
public import IsaWitness.Cycle.Interface.SveV1.MDecode

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open Cycle UserView Leak
set_option autoImplicit false

theorem undefinedAtDecode [IsaWitness.ModelIface.Step.StepFacts]
    [undef : IsaWitness.ModelIface.Step.S3Undef.Facts]
    {real : Type} [SailReal real] {s x z t : State}
    {w word : BitVec 32} {enc : __InstrEnc}
    (facts : DecodeEndFacts) (start : DecoderStart s x w)
    (run : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z)
    (handler : execHandler enc word (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) t) :
    EventsPrefix z t ∧ dataVATraceV3 (eventDelta z t) = [] := by
  obtain ⟨phase, cfg⟩ := facts.undefinedEntry real start run
  exact undefinedEvents phase cfg handler

open IsaWitness.ModelIface.Step.Cycle.L3A
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Translate
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts]
  {real : Type} [SailReal real] {s f x t : State} {w : BitVec 32}
  {drawn : __InstrEnc × BitVec 32}

theorem decoderExitEvents (facts : DecodeEndFacts) (start : DecoderStart s x w)
    (exit : RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t) :
    let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
    EventsPrefix z t ∧ dataVATraceV3 (eventDelta z t) = [] := by
  dsimp only
  rcases exit with ⟨z, u, run, pmu, done⟩ | ⟨ex, z, run, h⟩
  · rw [run]
    obtain ⟨pre, _, quiet⟩ := retire_noDataV3 (facts.retired real start run).1 pmu done
    exact ⟨pre, quiet⟩
  · rw [run]
    rcases h with ⟨taken, done⟩ | ⟨rfl, handler⟩
    · exact takenEvents (facts.taken real start run taken).1 done
    · exact undefinedAtDecode facts start run handler

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [ec : IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [fw : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreProof.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]

variable {c : Translate.Cfg} {acc : AccessDescriptor}

theorem decoderCycleEvents (facts : DecodeEndFacts) (H : FetchHyp s c acc)
    (matched : MatchesChipFull gb10 s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (k : DeltaKey) (hit : w &&& k.desc.mask = k.desc.value)
    (reach : ReachExec s f x drawn w)
    (exit : RetireOrTaken (__DecodeExecute (real := real) .__A64 w) drawn x t) :
    let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
    EventsPrefix s t ∧ EventsPrefix x z ∧ EventsPrefix z t ∧
      dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) := by
  have start : DecoderStart s x w :=
    ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, ⟨f, drawn, reach⟩⟩
  obtain ⟨δ, log⟩ := facts.eventPrefix real start
  have body := EventsPrefix.of_append log
  obtain ⟨post, quiet⟩ := decoderExitEvents facts start exit
  obtain ⟨ys, eq⟩ := post
  obtain ⟨all, same⟩ := (reachQuiet H reach host aligned view).around body
    (t := t) ⟨ys, eq, by rw [← eventDelta_of_append eq]; exact quiet⟩
  exact ⟨all, body, ⟨ys, eq⟩, same⟩

variable [IsaWitness.ModelIface.Arch.L6IrqEvents.Facts]

theorem cycleEvents {inv : Inventory} (cycles : CycleFacts inv) (facts : DecodeEndFacts)
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (k : DeltaKey) (hit : w &&& k.desc.mask = k.desc.value) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      BttNotReset final.regs ∧ EventsPrefix s final ∧
      ((cycleA64Word s = none ∧ dataVATraceV3 (eventDelta s final) = []) ∨
       (cycleA64Word s = some w ∧ ∃ drawn f x, ReachExec s f x drawn w ∧
         let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
         EventsPrefix x z ∧ EventsPrefix z final ∧
           dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta x z))) := by
  obtain ⟨final, run, reset, h⟩ := cycles real H matched aligned view k hit
  rcases h with ⟨absent, req, _, poll⟩ | ⟨seen, draw, f, x, reach, _, _, exit⟩
  · obtain ⟨pre, _, quiet⟩ := pollEvents H matched poll
    exact ⟨final, run, reset, pre, .inl ⟨absent, quiet⟩⟩
  · obtain ⟨pre, cuts⟩ :=
      decoderCycleEvents facts H matched host aligned view k hit reach exit
    exact ⟨final, run, reset, pre, .inr ⟨seen, draw, f, x, reach, cuts⟩⟩

end IsaWitness.Std.SveV1
