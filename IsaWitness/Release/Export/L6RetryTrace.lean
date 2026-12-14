/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6Retry
public import IsaWitness.ModelIface.Step.Export.L6RetryTrace

/-! # L6 L2 (M10) The SEE prefix is empty in the V3 data trace. -/

namespace IsaWitness.Release.Export.L6Retry
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Std.UserView
set_option autoImplicit false

/-- No primitive call has contributed a data event when execution raises SEE. -/
public theorem seeRaised_noDataV3 {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypG fullInventory inv s c acc) {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases)
    {x r : State} {e : exception}
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true) :
    EventsPrefixZva x r ∧ NoSveDataZva x r ∧ dataVATraceV3 (eventDelta x r) = [] := by
  exact IsaWitness.ModelIface.Step.Export.L6RetryTrace.emptyDelta
    (seeRaised_events H (d := d) hc hrun see)

end IsaWitness.Release.Export.L6Retry
