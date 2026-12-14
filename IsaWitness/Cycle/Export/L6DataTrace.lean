/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6DataTraceV2
public import IsaWitness.Cycle.Proof.L6.L3A.FlatAccessDefs

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Leak

/-- Discharge the frozen L4 interface. The event-level trace equivalence and cut lifts
are exported by ModelIface.Step.Export.L6DataTrace. -/
public theorem l6DataTraceFacts (canon : InventoryWitnesses) : L6DataTraceFacts canon where
  orderedCut_noSve h := h
  flatAccess_disjoint inj h₁ h₂ ne eq := by
    subst eq
    exact ne (inj _ _ _ trivial trivial h₁ h₂)

end IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model

public theorem noSveDataEventsV2_append (xs ys : List Event) :
    NoSveDataEventsV2 (xs ++ ys) ↔ NoSveDataEventsV2 xs ∧ NoSveDataEventsV2 ys := by
  simp only [NoSveDataEventsV2, List.forall_mem_append]

end IsaWitness.Std.Cycle.Proof
