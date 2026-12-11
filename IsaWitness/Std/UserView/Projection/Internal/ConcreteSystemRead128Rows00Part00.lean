/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemRead128Tactics

namespace IsaWitness.Std.UserView.ConcreteSystemRead128
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead128 from 0 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemRead128Scope.direct) as IsaWitness.Std.UserView.ConcreteSystemRead128.Leaf excluding [] by systemRead128Step

end
end IsaWitness.Std.UserView.ConcreteSystemRead128
