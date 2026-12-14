/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.L6MemFetchProj
public import IsaWitness.ModelIface.Step.Export.L6CycleEvents
public import IsaWitness.ModelIface.Step.Export.L6MemFetch

@[expose] public noncomputable section

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A

open IsaWitness.Cycle.Proof.L6.L3A
namespace IsaWitness.Export.L6FetchNoDataV3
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

end IsaWitness.Export.L6FetchNoDataV3
