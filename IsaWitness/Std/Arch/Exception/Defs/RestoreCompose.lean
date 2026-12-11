module
public import IsaWitness.Std.Arch.Exception.Internal.RestoreAlg

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.RestoreCompose` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.RestoreCompose`). -/

@[expose] public section

open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- Two locations are disjoint in both directions. -/
def Disj (l l' : Loc) : Prop := overlap l l' = false ∧ overlap l' l = false

end IsaWitness.Std.Exception
