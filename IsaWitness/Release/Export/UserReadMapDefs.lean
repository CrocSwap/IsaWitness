/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserReadOpenV3Defs

@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false

/-- The corrected read path needs only the walk and single-read trace obligations. -/
structure ReadTraceOpen : Prop extends ReadWalkOpen, ReadSingleOpen

end IsaWitness.Std.Leak.TypedMem
