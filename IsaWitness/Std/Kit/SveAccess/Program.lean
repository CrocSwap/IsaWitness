/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SveAccess.Trap
public import IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.VectorEnable
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.AlwaysErr

@[expose] public section
namespace IsaWitness.Std.SveAccess
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess Regime
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def vectorTrap (stream : Bool) (target : BitVec 2) : Prog :=
  if stream then smeTrap 0#25 target else sveTrap target

def checkVectorEL3 (stream : Bool) (next : Prog) : Prog :=
  let fp := if stream then testRegs (fun r => hasEL3 r && el3TrapEnabled r) (fpTrap EL3) next
    else checkEL3 next
  let failure :=
    if stream then vectorTrap true EL3
    else testRegs el3TrapUndefined (.raise (fun _ => .Error_Undefined ())) (vectorTrap false EL3)
  testRegs (fun r => hasEL3 r && VectorEnable.el3Blocked stream r) failure fp

def checkVectorEL2 (stream : Bool) (next : Prog) : Prog :=
  askEL2 fun enabled =>
    let rest := checkVectorEL3 stream next
    if enabled then
      let fp := testRegs el2TrapUsesFpen
        (testRegs el2TrapFpenDisabled (fpTrap EL2) rest) (testRegs el2TrapTfp (fpTrap EL2) rest)
      testRegs (VectorEnable.el2Blocked stream) (vectorTrap stream EL2) fp
    else rest

def checkVectorMode (stream : Bool) (next : Prog) : Prog :=
  .bump (if stream then 1711 else 1710) <|
    askHost fun host =>
      let rest := checkVectorEL2 stream next
      if host then rest else
        let fp := testRegs el1FpenDisabled (fpTrap EL1) rest
        testRegs (VectorEnable.el1Blocked stream) (vectorTrap stream EL1) fp

def checkSVE (next : Prog) : Prog :=
  testRegs streaming (checkVectorMode true next)
    (testRegs (fun r => featureAt r .FEAT_SME && !featureAt r .FEAT_SVE)
      (checkVectorMode true (smeTrap 2#25 EL0)) (checkVectorMode false next))

-- Generate the equations here so that downstream proofs share the same declarations.
attribute [local simp] vectorTrap checkVectorEL3 checkVectorEL2 checkVectorMode checkSVE

theorem ae_sveAccessTrap (level : BitVec 2) : AlwaysErr (SVEAccessTrap level) := by
  unfold SVEAccessTrap
  ae_auto [ae_take]

theorem ae_smeAccessTrap (code : SMEExceptionType) (level : BitVec 2) :
    AlwaysErr (SMEAccessTrap code level) := by
  unfold SMEAccessTrap
  ae_auto [ae_take]

end IsaWitness.Std.SveAccess
end
