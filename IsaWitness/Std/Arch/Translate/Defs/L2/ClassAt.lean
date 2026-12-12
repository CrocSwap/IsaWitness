/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.Translate.Internal.SveScope
public import IsaWitness.Std.Arch.Translate.Defs.L4.MA

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- Preserve the decoded MAIR class when the cache policy did not override it.
No address descriptor memory type is required on a translation fault. -/
def classAt (o : Outcome) (ad : AddressDescriptor) : Prop :=
  match o with
  | .ok _ a _ _ => a.forceNC = false → Proof.classRel a.mairByte ad.memattrs
  | .fault .. => True

end IsaWitness.Std.Translate.Proof
end
