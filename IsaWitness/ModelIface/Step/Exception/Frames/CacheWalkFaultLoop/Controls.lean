/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Features

@[expose] public noncomputable section
namespace IsaWitness.Std.UserView.Decode.CacheWalk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- TLB modelling and Realm Management Extension are disabled through the host walk. -/
def WalkOff (s : State) : Prop :=
  Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs .FEAT_RME = false

end IsaWitness.Std.UserView.Decode.CacheWalk
