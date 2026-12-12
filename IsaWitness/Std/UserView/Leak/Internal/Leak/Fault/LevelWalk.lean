/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.LevelLeaves
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.LevelLeaves
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000
set_option Elab.async false
private theorem wp (va : BitVec 64) :
    Keep (AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure va) := by
  unfold AArch64_GetS1TTWParams
  level_route
end IsaWitness.Std.Leak.AtEL
