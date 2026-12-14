/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.O1
public import IsaWitness.ModelIface.Decode.Interface.SveV1.R
public import IsaWitness.Chip.Interface.SveV1.LV2

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

/-- D1213 active Stage 1 contract. Exception entry can clear upper Z bits. -/
structure SuppliersV2 (inv : Inventory) (trace : VATrace) : Prop where
  routes : ∀ k, IsaWitness.ModelIface.Decode.SveV1.Routes k
  reg : RegFacts inv
  bytes : ByteFacts inv
  fold : FoldFacts
  events : TraceFacts trace
  view : UserView.SveViewFacts
  cycle : CycleFacts inv
  loads : LoadFactsV2 trace
  stores : StoreFacts trace

end IsaWitness.Std.SveV1
