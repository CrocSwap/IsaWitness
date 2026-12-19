/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- The DC / IC by-VA descriptor constructor followed by aligned translation. -/
def cacheTranslate (k : AccessType) (cr : CacheRecord) (va : BitVec 64) (size : Int) :
    SailM AddressDescriptor :=
  (NewAccDesc k >>= fun a => pure { a with
    cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }) >>=
    fun acc => AArch64_TranslateAddress va acc true size

end IsaWitness.Std.Leak
