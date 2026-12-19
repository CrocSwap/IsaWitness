/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Atomic.Synthetic.InterruptFetch
public import IsaWitness.Release.Export.UserSveInterrupt
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.ModelIface.Step.Export.UserSvcObserver
import IsaWitness.ModelIface.Arch.Export.S3Interrupt
import IsaWitness.ModelIface.Arch.Export.UserIrqEvents
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts

public section
namespace IsaWitness.Release.Export.UserInterruptExamples
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1 IsaWitness.Std.Cycle
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface
open ArmFull ArmFull.Functions IsaWitness.Std.Translate
open IsaWitness.Std.Exception.SvcDecode Sail
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local instance] stepSupplier

private theorem view :
    fetchWord? pending pending.regs._PC = some (readWordLE pending.mem 0x20000) := by
  refine Arch.S3Fetch.Facts.fetchWord_readWordLE pending _ irqConfig 0x20000 none rfl
    (by decide +kernel) ?_ (by decide +kernel) ?_
  · rw [pendingMemOf, mem]
    have h : (okResult (translate irqConfig byte fetchAccess pending.regs._PC)).any
        (fun r => r.1 == 0x20000 && r.2.isNone) = true := by decide +kernel
    cases e : okResult (translate irqConfig byte fetchAccess pending.regs._PC) with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      obtain ⟨a, u⟩ := p
      simp only [Option.any, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      rw [h.1, h.2]
  · intro i hi
    rw [pendingMemory]
    exact (backed (0x20000 + i) (by omega)).1

private theorem noWord : cycleA64Word pending = none := by
  cases h : cycleA64Word pending with
  | none => rfl
  | some w =>
    obtain ⟨req, t, draw, irq⟩ := interruptTaken
    obtain ⟨r, p, u, draw', skipped⟩ := Step.Export.UserSvcObserver.pendingFalse h
    rw [draw] at draw'
    cases draw'
    rw [irq] at skipped
    cases skipped

private theorem pendingMatch : MatchesChipFull gb10 pending.regs := by
  obtain ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩ := chipMatch
  exact ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩

theorem topLevelOfInterruptWitness :
    ModelFacts.Model.EndOfDecode.Facts ∧
    ∃ s t, ∃ real : Type, ∃ _ : SailReal real, ∃ req : InterruptReq,
      Debug.Off s ∧ cycleDraws s = .ok req s ∧
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  obtain ⟨req, t, draw, irq⟩ := interruptTaken
  exact ⟨inferInstance, pending, t, R, inst, req, pendingOff, draw, irq⟩

theorem interruptEventsWitness :
    ModelFacts.Model.EndOfDecode.Facts ∧
    Exists fun [Step.StepFacts] =>
      Step.S3SyncEnd.Facts ∧ Arch.S3Interrupt.Facts ∧ Arch.UserIrqEvents.Facts ∧
      Arch.S3Fetch.Facts ∧ Arch.ArchFacts.Exception.Internal.Run.Facts ∧
      Step.S3ExecChain.Facts ∧ Step.S3Prefix.Facts ∧
      ∃ real : Type, Exists fun [SailReal real] =>
        ∃ s t c acc w, FetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
          s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some w ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ cycleA64Word s = none := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  letI : SailReal R := inst
  obtain ⟨req, t, draw, irq⟩ := interruptTaken
  obtain ⟨c, acc, H⟩ := pendingFetch
  have run := topLevelOfInterrupt (real := R) pendingOff draw irq
  exact ⟨inferInstance, stepSupplier, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, R, inst, pending, t,
    c, acc, _, H, pendingMatch, by decide +kernel, view, run, noWord⟩

end IsaWitness.Release.Export.UserInterruptExamples
