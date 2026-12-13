module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Igp
public import IsaWitness.Arch.Interface.Translate.Spec
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Roots

/-! [F] definitions of `Translate/Defs/L2/S1Top` cited by ArchFacts (D694). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate

namespace IsaWitness.Std.Translate.Proof

/-- The state the steps after a leaf start from: for an instruction fetch, `InGuardedPage` holds the
leaf's GP bit
(written by `AArch64_S1Translate` when the walk reaches the leaf). -/
def leafBase (acc : AccessDescriptor) (R : Result) (t : State) : State :=
  match R.leaf with
  | some (_, _, d, _) => regsAt acc d t
  | none => t

end IsaWitness.Std.Translate.Proof
