/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserSvePoll
public import IsaWitness.ModelIface.Step.Export.SveV1.C

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open Leak Cycle UserView Exception.SvcDecode
set_option autoImplicit false

open IsaWitness.Chip IsaWitness.Chip.GB10
variable [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
  [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
  [IsaWitness.ModelIface.Arch.UserIrqEvents.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.Run.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3Prefix.Facts]

theorem interruptEvents {real : Type} [SailReal real] {s t : State}
    {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (absent : cycleA64Word s = none) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  refine interruptEventsOfPoll H matched ?_ run absent
  intro req v draw poll
  rw [observedOfPoll H draw poll aligned view]
  exact Option.some_ne_none _

end IsaWitness.Std.SveV1
