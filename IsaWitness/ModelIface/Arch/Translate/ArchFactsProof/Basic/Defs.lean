module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.ArchFacts

/-! Definitions of `IsaWitness.Std.Arch.Translate.ArchFactsProof.Basic` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.ArchFactsProof.Basic`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate

@[expose] public noncomputable section

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

/-- The byte `applyUpdate` writes at offset `k` of an update. -/
def updByte (ee : Bool) (u : LeafUpdate) (k : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - k else k)))

end IsaWitness.Std.ArchFacts
