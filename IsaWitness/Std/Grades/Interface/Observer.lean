/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

/-!
# Security Grades Observer Interface (D1634, Deliverable 1, [F])

Chip-agnostic architectural observer extending `IsaWitness.Std.CT.slot` to cover
explicit stores (payload erased), exceptions/faults (`takeException`,
`returnException`), barriers, cache maintenance, and TLBI.
-/
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- Erase the written payload of any memory-write event (explicit stores,
    translation-table AF/DBM updates, etc.), preserving PA, size, VA, access
    kind, and tag. -/
def gradeEraseValue : Event → Event
  | .memWrite pa n va k _ tag => .memWrite pa n va k none tag
  | e => e

/-- Extended per-event slot covering all architectural events: fetches, TTW
    reads/writes, explicit loads, explicit stores (payload erased), exceptions
    and faults (`takeException`, `returnException`), barriers, cache ops, and
    TLBI. -/
def gradeSlot : Event → Option Event
  | e@(.translationStart _) => some e
  | e@(.translationEnd _) => some e
  | e@(.memRead _ _ _ _ _) => some e
  | e@(.memWrite _ _ _ _ _ _) => some (gradeEraseValue e)
  | e@(.barrier _) => some e
  | e@(.barrierExt _) => some e
  | e@(.cacheOp _) => some e
  | e@(.tlbi _) => some e
  | e@(.takeException _) => some e
  | e@(.returnException _) => some e

/-- Every event in `es` is covered by `gradeSlot` (ruling out silent drops). -/
def GradeCovered (es : List Event) : Prop := none ∉ es.map gradeSlot

/-- Append-only event delta for one cycle (matches `IsaWitness.Std.Leak.eventDelta`). -/
def gradeEventDelta (s t : State) : List Event :=
  (t.events.extract s.events.size t.events.size).toList

/-- Cut witness for one cycle: `t.events = s.events ++ es` and every event is covered. -/
def GradeCut (s t : State) (es : List Event) : Prop :=
  t.events.toList = s.events.toList ++ es ∧ GradeCovered es

/-- Per-cycle observation: input PC and payload-erased event delta (agrees with
    `IsaWitness.Std.Leak.cycleLeak`). -/
abbrev CycleObs := BitVec 64 × List Event

/-- Compute the per-cycle observation from pre-state `s` to post-state `t`. -/
def gradeCycleObs (s t : State) : CycleObs :=
  (s.regs._PC, (gradeEventDelta s t).map gradeEraseValue)

/-- Multi-cycle observation trace. -/
abbrev TraceObs := List CycleObs

/-- Abstract single-cycle transition relation (instantiated in ModelIface/Release
    to Sail `__TopLevel` or `FormsStepAll.formsStep_all`). -/
abbrev StepRel := State → State → Prop

/-- `n`-step execution producing per-cycle trace `obs` in execution order. -/
inductive RunN (step : StepRel) : Nat → State → State → TraceObs → Prop where
  | zero (s : State) : RunN step 0 s s []
  | succ {n : Nat} {s m t : State} {obs : TraceObs} :
      step s m → RunN step n m t obs → RunN step (n + 1) s t (gradeCycleObs s m :: obs)

end IsaWitness.Std.Grades
