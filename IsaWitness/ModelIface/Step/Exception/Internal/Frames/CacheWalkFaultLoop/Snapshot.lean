/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Translate.Internal.Frames.CacheWalkFrame.Defs

@[expose] public noncomputable section
namespace IsaWitness.Std.UserView.Decode.CacheWalk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

abbrev Snapshot (s t : State) : Prop := walkSnapshot t = walkSnapshot s

end IsaWitness.Std.UserView.Decode.CacheWalk
