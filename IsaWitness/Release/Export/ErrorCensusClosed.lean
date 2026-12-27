/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.StaticCycle

/-! # User Lane L2 (`#214` `ErrorCensus`): Sail-closed `OtherFormRegs` over `staticForms` -/

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open Sail ArmFull
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Release.Export.Faults IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry

namespace IsaWitness.Release.Export.ErrorCensusClosed
set_option autoImplicit false

/-- **D1227 `ErrorCensus` (Row 214)**: reuses inventory register-update and raise census facts
via `staticChecked`, `directEntry`, and `simpleCalls` to prove `OtherFormRegs real inv s` for
the concrete `staticForms` class, with zero undischarged `ErrorCase` premises and zero `Facts`
typeclasses. -/
theorem errorCensus_static_closed {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG fullInventory inv s c acc)
    (covered : ∀ f W, inv f = some W → f ∈ staticForms) : OtherFormRegs real inv s :=
  staticRegs H covered

end IsaWitness.Release.Export.ErrorCensusClosed
end
