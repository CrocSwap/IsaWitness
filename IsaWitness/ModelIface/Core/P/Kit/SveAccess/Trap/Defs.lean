/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SveAccess.Trap.Defs
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess
public import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep
import IsaWitness.ModelIface.Core.P.Model.SimdAccess
import IsaWitness.ModelIface.Core.P.Model.Regime
import IsaWitness.ModelIface.Core.P.Model.BtiStep
import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep

@[expose] public noncomputable section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false


def routeTrap (kind : Exception) (code : BitVec 25) (target : BitVec 2) : Prog :=
  if target = EL1 then
    askEL2 fun enabled =>
      if enabled then
        testRegs hcrTge (enterTrap kind code EL2) (enterTrap kind code EL1)
      else enterTrap kind code EL1
  else enterTrap kind code target

def sveTrap (target : BitVec 2) : Prog := routeTrap .Exception_SVEAccessTrap 0#25 target

def smeTrap (code : BitVec 25) (target : BitVec 2) : Prog :=
  routeTrap .Exception_SMEAccessTrap code (if target = EL0 then EL1 else target)

end IsaWitness.Std.SveAccess
end
