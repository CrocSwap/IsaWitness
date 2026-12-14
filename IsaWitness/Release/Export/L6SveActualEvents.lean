/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SveCycleFacts
public import IsaWitness.Release.Export.L6SveDecoderLog
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.L6IrqEvents
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

import IsaWitness.ModelIface.Step.Export.HalfA4
public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10 Exception.SvcDecode Exception.Iesb Exception
set_option autoImplicit false
attribute [local instance] stepSupplier
open Leak
set_option maxRecDepth 18000
open IsaWitness.Forms.Impl.Forms.Sve (bytePrograms)
open IsaWitness.Std.Regime
set_option maxHeartbeats 600000

variable {real : Type} [SailReal real] {s f x z t : State}
  {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {k : DeltaKey}
  {drawn : __InstrEnc × BitVec 32}

theorem sveDecodeEnd : DecodeEndFacts := by
  apply decodeEndOfRelease
  intro real sr s x w start
  obtain ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, ⟨f, drawn, reach⟩⟩ := start
  exact ⟨k.desc.see, (selectedAtReach (real := real) H matched reach hit).1⟩

theorem observedLog (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (hit : w &&& k.desc.mask = k.desc.value) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) :
    let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
    EventsPrefix s t ∧ EventsPrefix x z ∧ EventsPrefix z t ∧
      dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) := by
  obtain ⟨phase, cfg⟩ := reachedPhase H reach
  have post := (selectedAtReach (real := real) H matched reach hit).1
  obtain ⟨u, _, exit, _⟩ := releaseSuffix drawn phase cfg post
  have run := topOfOutcome reach H.ready.cfg.debugOff exit
  rw [ok] at run
  cases run
  exact decoderCycleEvents sveDecodeEnd H matched host aligned view k hit reach exit

theorem successfulLog (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (hit : w &&& k.desc.mask = k.desc.value) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x = .ok () z) :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) := by
  have start : DecoderStart s x w :=
    ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, f, drawn, reach⟩
  have phase := sveDecodeEnd.retired real start dec
  obtain ⟨v, u, pmu, done, _⟩ := finishRetired phase
  have ok := topOfOutcome (real := real) reach H.ready.cfg.debugOff
    (t := u) (.inl ⟨z, v, dec, pmu, done⟩)
  have cuts := observedLog H reach hit matched host aligned view ok
  rw [dec] at cuts
  exact ⟨u, ok, cuts.1, cuts.2.2.2⟩

theorem undefinedLog (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (hit : w &&& k.desc.mask = k.desc.value) (matched : MatchesChipFull gb10 s.regs)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) t) :
    EventsPrefix z t ∧ dataVATraceV3 (eventDelta z t) = [] :=
  undefinedAtDecode sveDecodeEnd ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, f, drawn, reach⟩ dec entry

theorem selectedUndefinedRoute (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w)
    (hit : w &&& k.desc.mask = k.desc.value) (matched : MatchesChipFull gb10 s.regs)
    (dec : (__DecodeExecute (real := real) .__A64 w : SailM Unit) x =
      .error (.User (.Error_Undefined ())) z)
    (entry : execHandler drawn.1 drawn.2 (.Error_Undefined ()) z =
      .error (.User (.Error_ExceptionTaken ())) t) :
    let target := undefTarget (el2Enabled z).1 ((Register.HCR_EL2.get z.regs).getLsbD 27)
    ∃ (before : State) (rec : ExceptionRecord), before.regs = z.regs ∧ before.mem = z.mem ∧
      rec.exceptype = .Exception_Uncategorized ∧ (target = EL1 ∨ target = EL2) ∧
      AArch64_TakeException target rec z.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      Iesb.Receipt Iesb.entrySub target rec z.regs._PC 0 before t ∧
      t.regs.PSTATE.EL = target ∧ t.regs.bank_BitVec_64 (elrOf target) = z.regs._PC := by
  have start : DecoderStart s x w :=
    ⟨⟨c, acc, H⟩, matched, ⟨k, hit⟩, f, drawn, reach⟩
  obtain ⟨live, cfg⟩ := sveDecodeEnd.undefinedEntry real start dec
  exact undefinedRoute live cfg entry

theorem actualCycleEvents
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (k : DeltaKey) (hit : w &&& k.desc.mask = k.desc.value) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      BttNotReset final.regs ∧ EventsPrefix s final ∧
      ((cycleA64Word s = none ∧ dataVATraceV3 (eventDelta s final) = []) ∨
       (cycleA64Word s = some w ∧ ∃ drawn f x, ReachExec s f x drawn w ∧
         let z := resultState ((__DecodeExecute (real := real) .__A64 w : SailM Unit) x)
         EventsPrefix x z ∧ EventsPrefix z final ∧
           dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta x z))) := by
  exact cycleEvents sveCycleFacts sveDecodeEnd H matched host aligned view k hit

end IsaWitness.Std.SveV1
