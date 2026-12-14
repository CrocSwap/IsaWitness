/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.O1
public import IsaWitness.ModelIface.Decode.Interface.SveV1.R

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

/- Historical only. LoadFacts.failed is SUSPECT-FALSE (D1213). Use SuppliersV2. -/
/-- Supplier types for the phase-zero joins. No inhabitant or release is assumed. -/
structure Suppliers (inv : Inventory) (trace : VATrace) : Prop where
  routes : ∀ k, IsaWitness.ModelIface.Decode.SveV1.Routes k
  reg : RegFacts inv
  bytes : ByteFacts inv
  fold : FoldFacts
  events : TraceFacts trace
  view : UserView.SveViewFacts
  cycle : CycleFacts inv
  loads : LoadFacts trace
  stores : StoreFacts trace

/-- Separate Stage 2 suppliers. Neither is a premise of the single-cycle joins. -/
structure ScheduleSuppliers : Prop where
  cuts : CutFacts
  schedules : ScheduleFacts

end IsaWitness.Std.SveV1
