/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Memory.Defs.MpamIFetch` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem
open IsaWitness.Std.Mem
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
def partidIOf (el : BitVec 2) (r : Regs) : BitVec 16 :=
  if el == EL1 then _get_MPAM1_EL1_Type_PARTID_I (mpam1 r) else
      _get_MPAM0_EL1_Type_PARTID_I (Register.MPAM0_EL1.get r)

def pmgIOf (el : BitVec 2) (r : Regs) : BitVec 8 :=
  if el == EL1 then _get_MPAM1_EL1_Type_PMG_I (mpam1 r) else
      _get_MPAM0_EL1_Type_PMG_I (Register.MPAM0_EL1.get r)

def genPartidI (el : BitVec 2) (r : Regs) : BitVec 16 × Bool :=
  if ((BitVec.toNat (partidIOf el r)) >b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr
      r)))) then
    (DefaultPARTID, true)
  else if isVirtual el r then mapV r (partidIOf el r) else (partidIOf el r, false)

def genPartidISites (el : BitVec 2) (r : Regs) : List Nat :=
  [763] ++ el2Sites r ++
    (if ((BitVec.toNat (partidIOf el r)) >b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr
        r)))) then []
     else isVirtualSites r ++ (if isVirtual el r then mapVSites r (partidIOf el r) else []))

def genPmgI (el : BitVec 2) (perr : Bool) (r : Regs) : BitVec 8 :=
  if perr then DefaultPMG
  else if ((BitVec.toNat (pmgIOf el r)) ≤b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PMG_MAX (mpamidr r))
         : Int)) then
    pmgIOf el r
  else DefaultPMG

def genPmgISites (perr : Bool) (r : Regs) : List Nat := if perr then [] else [764] ++ el2Sites r

def genMpamI0 (r : Regs) (p : PARTIDspaceType) : MPAMinfo :=
  { mpam_sp := p, partid := (genPartidI (effEL r) r).1, pmg := genPmgI (effEL r) (genPartidI (effEL
      r) r).2 r }

def genMpamI0Sites (r : Regs) : List Nat :=
  [765, 766, 767] ++ el2Sites r ++ genPartidISites (effEL r) r ++ genPmgISites (genPartidI (effEL r)
      r).2 r

variable (r : Regs) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)
def mpamIFetch0 (r : Regs) : MPAMinfo :=
  if defaultFirst r then defaultInfo (p0 r)
  else if sdefltOn r && sdeflt r then defaultInfo (p2 r)
  else if !mpamEnabled r then defaultInfo (p2 r)
  else genMpamI0 r (p2 r)

def mpamIFetch0Sites (r : Regs) : List Nat :=
  768 :: security0Sites r ++
    (if defaultFirst r then [746]
     else p1Sites r ++
       (if sdefltOn r && sdeflt r then [746] else
           if !mpamEnabled r then [746] else genMpamI0Sites r))

end IsaWitness.Std.Mem
