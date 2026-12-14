/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.SveV1.M

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The request made by ordinary SVE byte transfers. Sail reads have tag=false and
ordinary writes leave the tag unchanged (none). ByteAccess.event uses a present tag. -/
def ByteAccess.logged (a : ByteAccess) : Event :=
  if a.store then
    .memWrite a.pa 1 (some a.va.toNat) (.AK_arch (.SAcc_SVE a.stream)) (some a.byte) none
  else .memRead a.pa 1 (some a.va.toNat) (.AK_arch (.SAcc_SVE a.stream)) false

end IsaWitness.Std.SveV1
