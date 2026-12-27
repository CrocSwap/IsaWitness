/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.Internal.L4.IrqNoDataV3
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.AsyncDescWrites
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchProjection
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.WalkDisjoint
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Defs.CodeBytesKept
public import IsaWitness.Release.Export.Defs.WalkBytesKept
public import IsaWitness.Release.Export.Proof.Translation.AsyncCode
public import IsaWitness.ModelIface.Step.Export.UserCycleEvents
public import IsaWitness.ModelIface.Step.Export.UserMemFetch

@[expose] public noncomputable section

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A

open IsaWitness.Cycle.Proof.User.Translation IsaWitness.Release.Export.Proof.Translation
namespace IsaWitness.Release.Export.FetchNoDataV3
set_option autoImplicit false

theorem reachFetch_noDataV3
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Arch.S3Interrupt.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
    [IsaWitness.ModelIface.Step.StepFacts]
    {canon inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} {drawn : __InstrEnc × BitVec 32}
    (H : S3HypG canon inv s c acc) (h : ReachFetch s t drawn) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (events_of_reachFetch H h)

end IsaWitness.Release.Export.FetchNoDataV3
