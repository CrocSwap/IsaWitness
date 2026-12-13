/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Debug.Defs.SysTablePmu
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.Base.Interface.Readiness

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
/-!
# Shared PMU query prefix in the MSR wrapper

The model evaluates this query even when the selected register is outside the PMU bank.
The counter count comes from IMPDEF; the accessible count is bounded even on the constrained draw
branch.
-/
-- CORE: preserve the exact occurrence state while proving the range guarantee of the finite oracle
-- draw.
namespace IsaWitness.Std.SysTable
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000



end
end IsaWitness.Std.SysTable
