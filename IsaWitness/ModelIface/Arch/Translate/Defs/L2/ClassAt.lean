/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.KitTranslate.Internal.SveScope
public import IsaWitness.ModelIface.Arch.Translate.Defs.L4.MA

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate
set_option autoImplicit false

omit hMF in
/-- Preserve the decoded MAIR class when the cache policy did not override it.
No address descriptor memory type is required on a translation fault. -/
def classAt (o : Outcome) (ad : AddressDescriptor) : Prop :=
  match o with
  | .ok _ a _ _ => a.forceNC = false → Proof.classRel a.mairByte ad.memattrs
  | .fault .. => True

end IsaWitness.Std.Translate.Proof
end
