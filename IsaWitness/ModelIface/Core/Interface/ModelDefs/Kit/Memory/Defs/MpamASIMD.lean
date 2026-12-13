/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.MpamASIMD` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false
def vectorPartidOf (stream : Bool) (el : BitVec 2) (r : Regs) : BitVec 16 :=
  if stream then _get_MPAMSM_EL1_Type_PARTID_D (Register.MPAMSM_EL1.get r) else partidOf el r

def vectorPmgOf (stream : Bool) (el : BitVec 2) (r : Regs) : BitVec 8 :=
  if stream then _get_MPAMSM_EL1_Type_PMG_D (Register.MPAMSM_EL1.get r) else pmgOf el r

def genVectorPartid (stream : Bool) (el : BitVec 2) (r : Regs) : BitVec 16 × Bool :=
  let entry := vectorPartidOf stream el r
  if ((BitVec.toNat entry) >b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr r)))) then
    (DefaultPARTID, true)
  else if isVirtual el r then mapV r entry else (entry, false)

def genVectorPartidSites (stream : Bool) (el : BitVec 2) (r : Regs) : List Nat :=
  let entry := vectorPartidOf stream el r
  [763] ++ el2Sites r ++
    (if ((BitVec.toNat entry) >b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr r)))) then
        []
     else isVirtualSites r ++ (if isVirtual el r then mapVSites r entry else []))

def genVectorPmg (stream : Bool) (el : BitVec 2) (perr : Bool) (r : Regs) : BitVec 8 :=
  let entry := vectorPmgOf stream el r
  if perr then DefaultPMG
  else if ((BitVec.toNat entry : Int) ≤b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PMG_MAX (mpamidr r))))
         then entry
  else DefaultPMG

def genVectorMpam (stream : Bool) (r : Regs) (p : PARTIDspaceType) : MPAMinfo :=
  let part := genVectorPartid stream (effEL r) r
  { mpam_sp := p, partid := part.1, pmg := genVectorPmg stream (effEL r) part.2 r }

def genVectorMpamSites (stream : Bool) (r : Regs) : List Nat :=
  [765, 766, 767] ++ el2Sites r ++ genVectorPartidSites stream (effEL r) r ++
    genPmgSites (genVectorPartid stream (effEL r) r).2 r

variable (r : Regs) (h32 : noAArch32Above r) (h64 : featureAt r .FEAT_AA64EL0 = true)
def mpamASIMD0 (r : Regs) : MPAMinfo :=
  if defaultFirst r then defaultInfo (p0 r)
  else if sdefltOn r && sdeflt r then defaultInfo (p2 r)
  else if !mpamEnabled r then defaultInfo (p2 r)
  else genVectorMpam (streaming r) r (p2 r)

def mpamASIMD0Sites (r : Regs) : List Nat :=
  768 :: security0Sites r ++
    (if defaultFirst r then [746]
     else p1Sites r ++
       (if sdefltOn r && sdeflt r then [746] else if !mpamEnabled r then [746]
        else genVectorMpamSites (streaming r) r))

end IsaWitness.Std.Mem
