module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.RestoreCompose
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.RestoreCompose` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Exception.Internal.RestoreCompose`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Exception
set_option autoImplicit false


end IsaWitness.Std.Exception
