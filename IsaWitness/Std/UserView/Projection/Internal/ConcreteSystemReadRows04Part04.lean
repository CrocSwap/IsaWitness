/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.ConcreteSystemReadTactics

namespace IsaWitness.Std.UserView.ConcreteSystemRead
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

#scoped_system_slice ArmFull.Functions.AArch64_AutoGen_SysRegRead__seg4 from 32 take 8
  using (@Agreement IsaWitness.Std.UserView.ConcreteSystemReadScope.direct) as IsaWitness.Std.UserView.ConcreteSystemRead.Leaf excluding [ArmFull.Functions.ID_AA64ISAR2_EL1_SysRegRead_c585336ab0c39b5d, ArmFull.Functions.ID_AA64PFR2_EL1_SysRegRead_c98524f93c119d97] by systemReadStep

end
end IsaWitness.Std.UserView.ConcreteSystemRead
