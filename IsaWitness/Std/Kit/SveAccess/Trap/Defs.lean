/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep

@[expose] public section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

def enterTrap (kind : Exception) (code : BitVec 25) (target : BitVec 2) : Prog :=
  .choose 721 (.model .«ExceptionRecord») fun seed =>
  .choose 137 (.model .«PASpace») fun space =>
  .choose 6 (.bits 56) fun address =>
  .call (fun s =>
    .exc (.takeException target
      { smTrapRecord seed space address with exceptype := kind, syndrome := code } s.regs._PC 0))
    (fun _ => .done)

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
