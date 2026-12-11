/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemWriteSctlrEl2Update
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemWriteSctlrEl1Update
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemWriteTactics

namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

theorem Leaf.ArmFull.Functions.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8 :
    prop_stmt% @_root_.ArmFull.Functions.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8 (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) := by
  intros
  unfold _root_.ArmFull.Functions.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8
  systemWriteStep


end
end IsaWitness.Std.UserView.ConcreteSystemWrite
