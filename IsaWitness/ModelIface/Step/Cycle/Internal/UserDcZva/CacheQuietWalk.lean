/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.S3TypedWalkTraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
public import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.SyncEndNoDataV3

/-! # D378/A26/D1167: `CacheQuietWalk` — empty V3 trace on DC/IC by-VA walk (Row 155) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- **D1167 `CacheQuietWalk` (Row 155)**: any DC or IC maintenance-by-VA translation walk whose
events satisfy `WalkEventV3` and whose logged read addresses lie in the abstract `translate`
reads under `DataMemoryBacked x` has empty `dataVATraceV3` and `NoSveData x u`. -/
theorem cache_quiet_walk {x u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (hk : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC)
    (ram : Cycle.DataMemoryBacked x) (hcfg : cfgAt x va = some c)
    (pref : EventsPrefix x u)
    (walk : ∀ e ∈ eventDelta x u, WalkEventV3 e)
    (reads : ∀ pa len v k tag, Event.memRead pa len v k tag ∈ eventDelta x u →
      pa ∈ (translate c (memOf x) (accessOf acc true) va).reads) :
    EventsPrefix x u ∧ NoSveData x u ∧ dataVATraceV3 (eventDelta x u) = [] := by
  have nf : (accessOf acc true).fetch = false := by
    unfold accessOf
    rcases hk with h | h <;> rw [h] <;> rfl
  have hv3 : dataVATraceV3 (eventDelta x u) = [] := by
    apply Sve.quiet walk
    rintro _ he pa len v k tag rfl
    have hb := ram.walkBacked va c hcfg (accessOf acc true) nf pa (reads _ _ _ _ _ he) 0 (by decide)
    exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1
  have hlen := dataVATraceV3_length (eventDelta x u)
  rw [hv3, List.length_nil] at hlen
  have hv2 : dataVATraceV2 (eventDelta x u) = [] :=
    List.length_eq_zero_iff.mp (by omega)
  have hns : NoSveData x u := noSveData_of_traceEq (hv3.trans hv2.symm)
  exact ⟨pref, hns, hv3⟩

end IsaWitness.Std.Leak
