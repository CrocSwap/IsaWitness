/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView
set_option autoImplicit false

abbrev quiet : Prog → Prop :=
  (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)

end IsaWitness.Release.Export.FormInventory
