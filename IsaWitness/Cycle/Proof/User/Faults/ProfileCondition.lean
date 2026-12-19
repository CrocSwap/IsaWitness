/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ErrorQuietDefs
public import IsaWitness.Cycle.Proof.User.Effects.ProjectionLocations
public import IsaWitness.Cycle.Interface.S3.Calls

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

/-- The suffix after a projected write may contain a total profiling operation. -/
def ProfileOrder (p : Prog) : Prop :=
  Effects.Prog.ErrorQuiet (Exception.Iesb.entryReadLocs ++ Effects.errorOrderUserLocs)
    @PartTakenTerm p

end IsaWitness.Cycle.Proof.User.Faults
