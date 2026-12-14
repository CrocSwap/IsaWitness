/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.CacheQuietWalk
public import IsaWitness.ModelIface.Step.Cycle.Internal.L4.EntryNoDataV3

/-! # D378/A26/D1167: `CacheAbortQuiet` — faulting cache walk V3-empty (Row 157) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Exception
open IsaWitness.ModelIface.Step.Leak.L3A
open IsaWitness.ModelIface.Step.Cycle.L3A IsaWitness.ModelIface.Step.Cycle.L4

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- **D1167 `CacheAbortQuiet` (Row 157)**: a faulting DC/IC cache translation walk (backed in
`DataMemoryBacked x` with `WalkEventV3`) followed by actual exception entry
`AArch64_TakeException` under typed controls (`Drive.Same`, `Iesb.EntryCtx`, `CatchQuiet`)
produces `EventsPrefix x t`, `NoSveData x t`, and empty `dataVATraceV3 (eventDelta x t)`. -/
theorem cache_abort_quiet {x u before t : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64} {off : Int}
    {e : exception}
    (hk : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC)
    (ram : Cycle.DataMemoryBacked x) (hcfg : cfgAt x va = some c)
    (pref : EventsPrefix x u)
    (walk : ∀ ev ∈ eventDelta x u, WalkEventV3 ev)
    (reads : ∀ pa len v k tag, Event.memRead pa len v k tag ∈ eventDelta x u →
      pa ∈ (translate c (memOf x) (accessOf acc true) va).reads)
    (same : Drive.Same u before) (hc : Iesb.EntryCtx el before) (hq : CatchQuiet before)
    (hTake : AArch64_TakeException el rec ret off before = .error (.User e) t) :
    EventsPrefix x t ∧ NoSveData x t ∧ dataVATraceV3 (eventDelta x t) = [] :=
  noDataV3_trans
    (cache_quiet_walk hk ram hcfg pref walk reads)
    (entry_noDataV3 same hc hq hTake)

end IsaWitness.Std.Leak
