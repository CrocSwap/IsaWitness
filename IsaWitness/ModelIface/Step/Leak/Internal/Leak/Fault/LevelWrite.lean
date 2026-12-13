/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.WKeep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
    IsaWitness.Std.Kit.Closure.WKeep
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
@[expose] public section
def level : RegisterRef Regs (BitVec 2) where
  get := fun r => r.PSTATE.EL
  set := fun el r => { r with PSTATE := { r.PSTATE with EL := el } }
write_keep Keep : level
end
end IsaWitness.Std.Leak.AtEL
