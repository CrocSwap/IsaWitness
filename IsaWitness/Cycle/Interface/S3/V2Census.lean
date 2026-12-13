/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.CensusDefs

/-!
# S3 V2 census facts ([F], additive; D793, cycle-design / lane-c seam)

The census-side premises of the v10 S3 V2 top `s3_partTaken_final_scoped_v2`, in the binder
types of v10 `s3_partTaken_of_gaps2_scoped`, over the rewrite's `S3HypG canon` (the rewrite has
no `S3Hyp`): the part-taken census at `CensusQ` (the top's `Q`) and per-program draw safety.

The other premises are not fields: `HeavyFormsSeeFree` is per form
(`Cycle.Proof.CensusSee.form_seeFree`), and `ModelCallsNoSee` (D812), `DcLeavesResV2` (D820)
and `SysRegDispatchRes` (D743) stay named OPEN hypotheses of the top.
-/

set_option autoImplicit false
namespace IsaWitness.Cycle.Interface.S3.V2Census
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

@[expose] public section

/-- The census-side premises of the S3 V2 top for inventories under `canon`. -/
class Facts (canon : InventoryWitnesses) : Prop where
  /-- Gap 1a: the part-taken census at `CensusQ`. -/
  census : ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor),
    S3HypG canon inv s c acc → PartTakenInventoryCensus2 @CensusQ inv
  /-- Gap 1b: draw safety, per program. -/
  drawsSafe : ∀ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : IsaWitness.ModelIface.Model.AccessDescriptor),
    S3HypG canon inv s c acc → ∀ (f : Form) (w : FormWitness f), inv f = some w →
    ∀ (real : Type) [IsaWitness.ModelIface.Model.SailReal real]
      [IsaWitness.ModelIface.Model.SailReal.Laws real] (cs : Case w.spec.Fields),
      cs ∈ w.spec.cases → ∀ fields, (cs.prog real fields).DrawsSafe

end

end IsaWitness.Cycle.Interface.S3.V2Census
