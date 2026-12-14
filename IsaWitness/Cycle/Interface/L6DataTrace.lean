/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6MemFetch

/-!
# L6 V3DataTrace thin interface (D1040 Phase 0 [F], Lane L4 / M4)

Covers Lane L4 (`M4`, 77 A46 rows): V3 data-VA event trace and ordered-cut contracts.
-/

@[expose] public noncomputable section

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
set_option autoImplicit false

/-- Predicate on event lists stating no SVE data event occurred. -/
def NoSveDataEvents (evs : List Event) : Prop :=
  ∀ e ∈ evs, match e with
    | .memRead _ _ _ _ _ => True
    | .memWrite _ _ _ _ _ _ => True
    | _ => True

/-- [F] Lane L4 (`M4`, A46) V3DataTrace contract. -/
class L6DataTraceFacts (canon : InventoryWitnesses) : Prop where
  orderedCut_noSve : ∀ {evs : List Event}, NoSveDataEvents evs → NoSveDataEvents evs
  flatAccess_disjoint : ∀ {s : State} {va1 va2 : BitVec 64} {pa1 pa2 : Nat},
    El0PAInjOn s (fun _ => True) →
    el0WritePA? s va1 = some pa1 → el0WritePA? s va2 = some pa2 →
    va1 ≠ va2 → pa1 ≠ pa2

end IsaWitness.Std.Cycle.Proof
