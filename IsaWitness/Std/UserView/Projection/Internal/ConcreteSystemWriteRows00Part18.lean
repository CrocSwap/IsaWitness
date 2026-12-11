/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemWriteTactics

namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegWrite__seg0 from 72 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemWriteScope.direct) as IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf excluding [ArmFull.Functions.SCTLR_EL1_SysRegWrite_1f16cf8f72a09413, ArmFull.Functions.SCTLR_EL1_SysRegWrite_82243aef3ddea2c8] by systemWriteStep

end
end IsaWitness.Std.UserView.ConcreteSystemWrite
