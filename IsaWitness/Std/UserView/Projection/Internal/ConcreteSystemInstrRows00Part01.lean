/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemAddrTranslateCore4
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemDataCacheCore0
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemGcsSpecialCore0
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemMemZeroAgreement
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemInstrTactics

namespace IsaWitness.Std.UserView.ConcreteSystemInstr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysOpsWrite from 4 take 4
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrScope.direct) as IsaWitness.Std.UserView.ConcreteSystemInstr.Leaf excluding [ArmFull.Functions.AT_S1E0R_SysOpsWrite_40187a824e445931, ArmFull.Functions.AT_S1E0W_SysOpsWrite_5d5981498f3ff63f, ArmFull.Functions.AT_S1E1RP_SysOpsWrite_597c8bbb547c9cc7] by systemInstrStep

end
end IsaWitness.Std.UserView.ConcreteSystemInstr
