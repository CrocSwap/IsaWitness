/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

/-- EL0 control checks shared by vector memory and arithmetic. -/
structure FPAccess (r : Regs) : Prop where
  el1 : hostAt r = false → el1FpenDisabled r = false
  el2 : el2At r = true → el2TrapUsesFpen r = true → el2TrapFpenDisabled r = false
  tfp : el2At r = true → el2TrapUsesFpen r = false → el2TrapTfp r = false
  el3 : (hasEL3 r && el3TrapEnabled r) = false

/-- Arithmetic in streaming mode also needs FA64 at each participating level. -/
structure Access (r : Regs) : Prop extends FPAccess r where
  fa64 : streaming r = true → featureAt r .FEAT_SME_FA64 = true ∧
    (hostAt r || fullA64El1 r) = true ∧
    (!(el2At r && !fullA64El2 r) && !(hasEL3 r && !fullA64El3 r)) = true

/-- Draw sites in execution order along the enabled path. -/
def accessSites (r : Regs) : List Nat :=
  hostSites r ++ (if hostAt r then [] else [2417]) ++ el2Sites r ++
    (if el2At r && el2TrapUsesFpen r then [2416] else []) ++
    (if streaming r then hostSites r ++ el2Sites r else [])

def writeSites (r : Regs) : List Nat :=
  lengthSites (streaming r) r ++ (activePlan r).2

/-- The actual labelled Boolean draw selects whether to zero the full Z tail.
V writes with a narrow result use the same update as 128-bit writes. -/
def writeEnd {n : Nat} (dst : Fin 32) (v : BitVec n) (s : State) : State :=
  let t := BtiStep.bumpsState (writeSites s.regs) s
  let vl := if (activePlan s.regs).1 then lengthAt s.regs else 128
  let z := SimdReg.updatedZValue s.regs._Z[dst] v vl (Regime.drawBool 514 t)
  { bumpState 514 t with regs := SimdReg.updateZ dst z s.regs }

def seen (see : Int) (s : State) : State :=
  { s with regs := Register.SEE.set see s.regs }

/-- Successful SIMD decoder entry after SEE and the branch target check. -/
def Enabled (see : Int) (s : State) : Prop :=
  (featureAt s.regs .FEAT_BTI = true → btiFault (seen see s) = false) ∧
    Access (seen see s).regs

def accessEnd (s : State) : State := BtiStep.bumpsState (accessSites s.regs) s

end IsaWitness.Release.TwoRun.Simd
