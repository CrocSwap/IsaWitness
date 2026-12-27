/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

@[expose] public section

namespace IsaWitness.Release.Export.KitPie

set_option autoImplicit false

/-- The load base is 4 KiB-aligned (`ADRP` pages shift with it). -/
def Aligned (b : BitVec 64) : Prop := b.toNat % 4096 = 0

/-- The run address of link address `a` at load base `b`. -/
abbrev atB (b a : BitVec 64) : BitVec 64 := b + a

end IsaWitness.Release.Export.KitPie
