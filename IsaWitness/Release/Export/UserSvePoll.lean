/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.SveV1.M
public import IsaWitness.Cycle.Export.S3V2Surge

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView Cycle Exception Exception.SvcDecode IsaWitness.Chip IsaWitness.Chip.GB10 Leak
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {real : Type} [SailReal real]

theorem topLevelOfInterrupt {req : InterruptReq} (off : Debug.Off s)
    (draw : cycleDraws s = .ok req s)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
  have split := IsaWitness.Export.S3V2Surge.topLevel_eq
  unfold Cycle.Proof.S3V2F.topLevel_eq at split
  rw [split real s off]
  simp only [bind, EStateM.bind, draw, Cycle.Proof.interruptCatch, sailTryCatch,
    PreSail.sailTryCatch, EStateM.tryCatch, taken]
  rfl

variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
  [IsaWitness.ModelIface.Arch.UserIrqEvents.Facts]

theorem interruptEventsOfPoll (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (observer : ∀ {req v}, cycleDraws s = .ok req s →
      TakePendingInterrupts req s = .ok false v → cycleA64Word s ≠ none)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (absent : cycleA64Word s = none) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨req, v, draw, poll | taken⟩ := matchedPoll H matched
  · exact (observer draw poll absent).elim
  · have ok := topLevelOfInterrupt (real := real) H.ready.cfg.debugOff draw taken
    rw [run] at ok
    cases ok
    exact pollEvents H matched taken

end IsaWitness.Std.SveV1
