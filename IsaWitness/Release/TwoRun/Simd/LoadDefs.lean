/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.AccessDefs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs

@[expose] public noncomputable section
namespace IsaWitness.Release.TwoRun.Simd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable
set_option autoImplicit false

open IsaWitness.Std.LdstKit

/-- Unscaled SIMD loads use CheckFPEnabled. Only the SP base takes the
stack-alignment check. -/
def LoadEnabled (i : Int) (rn : BitVec 5) (s : State) : Prop :=
  (featureAt s.regs .FEAT_BTI = true → btiFault (seen i s) = false) ∧
    FPAccess (seen i s).regs ∧ (rn.toNat = 31 → spBad (seen i s).regs = false)

def descriptorStart (s : State) : State :=
  let r := s.regs
  let sites := hostSites r ++ (if hostAt r then [] else [2417]) ++ el2Sites r ++
    (if el2At r && el2TrapUsesFpen r then [2416] else [])
  bumpState 4613 (bumpState 4612 (BtiStep.bumpsState sites s))

def loadDescriptor (rn : BitVec 5) (s : State) : AccessDescriptor :=
  Mem.accASIMD0 .MemOp_LOAD false (rn.toNat != 31) (Mem.adDraw (descriptorStart s)) s.regs

def readStart (rn : BitVec 5) (s : State) : State :=
  let t := skipState (Mem.accVectorSites s.regs) (bumpState 769 (descriptorStart s))
  if rn.toNat = 31 then spCheckState t else t

def loadAddress (rn : BitVec 5) (imm : BitVec 9) (r : Regs) : BitVec 64 :=
  (if rn.toNat = 31 then r.SP_EL0 else Forms.AddSubShift.rd64 rn r) + sign_extend imm 64

/-- The only remaining memory computation at the read boundary. -/
def loadRead (n : Nat) (rn : BitVec 5) (imm : BitVec 9) (s : State) : SailM (BitVec (n * 8)) :=
  (Mem.Call.read (loadAddress rn imm s.regs) n (loadDescriptor rn s)).run

def sampleEnd (s : State) : State :=
  if Register.SPESampleInFlight.get s.regs then { s with regs := speSIMDFP s.regs } else s

def loadEnd {n : Nat} (d : Fin 32) (v : BitVec n) (s : State) : State :=
  sampleEnd (writeEnd d v s)

end IsaWitness.Release.TwoRun.Simd
