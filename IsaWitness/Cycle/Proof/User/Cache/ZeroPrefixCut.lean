/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.ZeroPrefixFrame
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate
namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- V3 specialization of `ZeroPrefixFrame` to `Translate.el0ReadByte?`. -/
abbrev ZeroPrefixCutV3 (s t : State) (start k w n : Nat)
    (W : List (BitVec 64 × BitVec 8)) : Prop :=
  ZeroPrefixFrame (el0ReadByte? s) (el0ReadByte? t) start k w n W

end IsaWitness.Cycle.Proof.User.Cache
