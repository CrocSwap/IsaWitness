/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserReadOpenV3Defs

@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

/-- Four trace obligations and the two legacy map assumptions remain. -/
structure ReadOpenV4 : Prop extends ReadWalkOpen, ReadSingleOpen, ReadLegacyMapOpen

end IsaWitness.Std.Leak.TypedMem
