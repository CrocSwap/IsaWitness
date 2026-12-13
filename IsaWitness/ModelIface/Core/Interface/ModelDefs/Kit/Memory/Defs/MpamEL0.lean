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
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.MpamEL0` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false
def mpam2 (r : Regs) : BitVec 64 := Register.MPAM2_EL2.get r

def mpam3 (r : Regs) : BitVec 64 :=
  BitVec.update (Register._MPAM3_EL3.get r) 63 (Bit (BitVec.slice (mpam2 r) 63 1))

def mpam1 (r : Regs) : BitVec 64 :=
  if haveEL r EL3 then
      BitVec.update (Register._MPAM1_EL1.get r) 63 (Bit (BitVec.slice (mpam3 r) 63 1))
  else BitVec.update (Register._MPAM1_EL1.get r) 63 (Bit (BitVec.slice (mpam2 r) 63 1))

def mpamEnabled (r : Regs) : Bool :=
  if haveEL r EL3 then _get_MPAM3_EL3_Type_MPAMEN (mpam3 r) == 1#1
  else if haveEL r EL2 then _get_MPAM2_EL2_Type_MPAMEN (mpam2 r) == 1#1
  else _get_MPAM1_EL1_Type_MPAMEN (mpam1 r) == 1#1

def usePrimaryEL2 (r : Regs) : Bool :=
  if _get_MPAM3_EL3_Type_ALTSP_HEN (mpam3 r) == 0#1 then
      _get_MPAM3_EL3_Type_ALTSP_HFC (mpam3 r) == 0#1
  else if !mpamEnabled r then true
  else _get_MPAM2_EL2_Type_ALTSP_EL2 (mpam2 r) == 0#1

def usePrimaryEL10 (r : Regs) : Bool :=
  if _get_MPAM3_EL3_Type_ALTSP_HEN (mpam3 r) == 0#1 then
      _get_MPAM3_EL3_Type_ALTSP_HFC (mpam3 r) == 0#1
  else if !mpamEnabled r then true
  else if !el2At r then true
  else _get_MPAM2_EL2_Type_ALTSP_HFC (mpam2 r) == 0#1

def usePrimaryEL10Sites (r : Regs) : List Nat :=
  if _get_MPAM3_EL3_Type_ALTSP_HEN (mpam3 r) == 0#1 then []
  else if !mpamEnabled r then []
  else el2Sites r

def altSecure0 (r : Regs) (p : PARTIDspaceType) : PARTIDspaceType :=
  if el2At r then
    (if hostAt r then (if !usePrimaryEL2 r then PARTIDspaceType.PIdSpace_NonSecure else p)
     else (if !usePrimaryEL10 r then PARTIDspaceType.PIdSpace_NonSecure else p))
  else if (if _get_MPAM3_EL3_Type_ALTSP_HEN (mpam3 r) == 0#1 then
         _get_MPAM3_EL3_Type_ALTSP_HFC (mpam3 r) == 1#1
      else false) then PARTIDspaceType.PIdSpace_NonSecure else p

def altSecure0Sites (r : Regs) : List Nat :=
  el2Sites r ++ (if el2At r then hostSites r ++ (if hostAt r then [] else usePrimaryEL10Sites r)
      else [])

def altRealm0 (r : Regs) (p : PARTIDspaceType) : PARTIDspaceType :=
  if hostAt r then (if !usePrimaryEL2 r then PARTIDspaceType.PIdSpace_NonSecure else p)
  else (if !usePrimaryEL10 r then PARTIDspaceType.PIdSpace_NonSecure else p)

def altRealm0Sites (r : Regs) : List Nat := hostSites r ++ (if hostAt r then [] else
    usePrimaryEL10Sites r)

def altSpace0 (r : Regs) (sec : SecurityState) (p : PARTIDspaceType) : PARTIDspaceType :=
  match sec with
  | .SS_Secure => if p == PARTIDspaceType.PIdSpace_NonSecure then p else altSecure0 r p
  | .SS_Realm => altRealm0 r p
  | _ => p

def altSpace0Sites (r : Regs) (sec : SecurityState) (p : PARTIDspaceType) : List Nat :=
  match sec with
  | .SS_Secure => if p == PARTIDspaceType.PIdSpace_NonSecure then [] else altSecure0Sites r
  | .SS_Realm => altRealm0Sites r
  | _ => []

def mpamidr (r : Regs) : BitVec 64 := Register.MPAMIDR_EL1.get r

def mpamhcr (r : Regs) : BitVec 64 := Register.MPAMHCR_EL2.get r

def hcr2 (r : Regs) : BitVec 64 := Register.HCR_EL2.get r

def vpmv (r : Regs) : BitVec 64 := Register.MPAMVPMV_EL2.get r

def partidOf (el : BitVec 2) (r : Regs) : BitVec 16 :=
  if el == EL1 then _get_MPAM1_EL1_Type_PARTID_D (mpam1 r) else
      _get_MPAM0_EL1_Type_PARTID_D (Register.MPAM0_EL1.get r)

def pmgOf (el : BitVec 2) (r : Regs) : BitVec 8 :=
  if el == EL1 then _get_MPAM1_EL1_Type_PMG_D (mpam1 r) else
      _get_MPAM0_EL1_Type_PMG_D (Register.MPAM0_EL1.get r)

def isVirtual (el : BitVec 2) (r : Regs) : Bool :=
  (_get_MPAMIDR_EL1_Type_HAS_HCR (mpamidr r) == 1#1 && el2At r) &&
    ((el == EL0 && _get_MPAMHCR_EL2_Type_EL0_VPMEN (mpamhcr r) == 1#1 &&
        (_get_HCR_EL2_Type_E2H (hcr2 r) == 0#1 || _get_HCR_EL2_Type_TGE (hcr2 r) == 0#1)) ||
      (el == EL1 && _get_MPAMHCR_EL2_Type_EL1_VPMEN (mpamhcr r) == 1#1))

def isVirtualSites (r : Regs) : List Nat :=
  if _get_MPAMIDR_EL1_Type_HAS_HCR (mpamidr r) == 1#1 then el2Sites r else []

def virtOf (r : Regs) (v : BitVec 16) : Int :=
  let vpartid_max : Int := (Int.shiftl (BitVec.toNat (_get_MPAMIDR_EL1_Type_VPMR_MAX (mpamidr r)))
      2) +i 3
  if ((BitVec.toNat v) >b vpartid_max) then fmod_int (BitVec.toNat v) (vpartid_max +i 1) else
      BitVec.toNat v

def vpmwOf (r : Regs) (vpartid : Int) : BitVec 16 :=
  let vpmw : BitVec 64 :=
    match fdiv_int vpartid 4 with
    | 0 => Register.MPAMVPM0_EL2.get r
    | 1 => Register.MPAMVPM1_EL2.get r
    | 2 => Register.MPAMVPM2_EL2.get r
    | 3 => Register.MPAMVPM3_EL2.get r
    | 4 => Register.MPAMVPM4_EL2.get r
    | 5 => Register.MPAMVPM5_EL2.get r
    | 6 => Register.MPAMVPM6_EL2.get r
    | 7 => Register.MPAMVPM7_EL2.get r
    | _ => Zeros (n := 64)
  BitVec.slice vpmw (Sail.Int.toNatChecked ((fmod_int vpartid 4) *i 16)) 16

def vbit (r : Regs) (v : BitVec 16) : Bool :=
  BitVec.setWidth 1 (BitVec.join1 [BitVec.access (vpmv r) (Sail.Int.toNatChecked (virtOf r v))]) ==
      1#1

def mapV (r : Regs) (v : BitVec 16) : BitVec 16 × Bool :=
  let er : Bool × BitVec 16 :=
    if vbit r v then (false, vpmwOf r (virtOf r v))
    else if BitVec.setWidth 1 (BitVec.join1 [BitVec.access (vpmv r) 0]) == 1#1 then
      (false, BitVec.slice (Register.MPAMVPM0_EL2.get r) 0 16)
    else (true, DefaultPARTID)
  let fin : Bool × BitVec 16 :=
    if ((BitVec.toNat er.2) >b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr r)) : Int))
        then
      (true, DefaultPARTID)
    else er
  (fin.2, fin.1)

def mapVSites (r : Regs) (v : BitVec 16) : List Nat := [759, 760] ++ (if vbit r v then [758] else
    [])

def genPartid (el : BitVec 2) (r : Regs) : BitVec 16 × Bool :=
  if ((BitVec.toNat (partidOf el r)) >b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr
      r)))) then
    (DefaultPARTID, true)
  else if isVirtual el r then mapV r (partidOf el r) else (partidOf el r, false)

def genPartidSites (el : BitVec 2) (r : Regs) : List Nat :=
  [763] ++ el2Sites r ++
    (if ((BitVec.toNat (partidOf el r)) >b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PARTID_MAX (mpamidr
        r)))) then []
     else isVirtualSites r ++ (if isVirtual el r then mapVSites r (partidOf el r) else []))

def genPmg (el : BitVec 2) (perr : Bool) (r : Regs) : BitVec 8 :=
  if perr then DefaultPMG
  else if ((BitVec.toNat (pmgOf el r)) ≤b (BitVec.toNat (_get_MPAMIDR_EL1_Type_PMG_MAX (mpamidr r))
         : Int)) then
    pmgOf el r
  else DefaultPMG

def genPmgSites (perr : Bool) (r : Regs) : List Nat := if perr then [] else [764] ++ el2Sites r

def gstplk (r : Regs) : Bool :=
  el2At r && _get_MPAMHCR_EL2_Type_GSTAPP_PLK (mpamhcr r) == 1#1 && _get_HCR_EL2_Type_TGE (hcr2 r)
      == 0#1

def effEL (r : Regs) : BitVec 2 := if gstplk r then EL1 else EL0

def genMpam0 (r : Regs) (p : PARTIDspaceType) : MPAMinfo :=
  { mpam_sp := p, partid := (genPartid (effEL r) r).1, pmg := genPmg (effEL r) (genPartid (effEL r)
      r).2 r }

def genMpam0Sites (r : Regs) : List Nat :=
  [765, 766, 767] ++ el2Sites r ++ genPartidSites (effEL r) r ++ genPmgSites (genPartid (effEL r)
      r).2 r

def defaultInfo (p : PARTIDspaceType) : MPAMinfo :=
    { mpam_sp := p, partid := DefaultPARTID, pmg := DefaultPMG }

/-- The draw sites `SecurityStateAtEL EL0` advances. -/
def security0Sites (r : Regs) : List Nat :=
  503 :: (if featureAt r .FEAT_RME then [] else if !haveEL r EL3 then []
    else if hasEL3 r then [490, 487, 488] else [487, 488])

def p0 (r : Regs) : PARTIDspaceType := PARTIDspaceFromSS (security0 r)

def defaultFirst (r : Regs) : Bool := (p0 r == PARTIDspaceType.PIdSpace_NonSecure) && !mpamEnabled r

def altOn (r : Regs) : Bool := featureAt r .FEAT_RME && _get_MPAMIDR_EL1_Type_HAS_ALTSP (mpamidr r)
    == 1#1

def p1 (r : Regs) : PARTIDspaceType := if altOn r then altSpace0 r (security0 r) (p0 r) else p0 r

def p1Sites (r : Regs) : List Nat := if altOn r then altSpace0Sites r (security0 r) (p0 r) else []

def forceOn (r : Regs) : Bool :=
  featureAt r .FEAT_MPAMv0p1 && _get_MPAMIDR_EL1_Type_HAS_FORCE_NS (mpamidr r) == 1#1

def p2 (r : Regs) : PARTIDspaceType :=
  if forceOn r then
    (if (_get_MPAM3_EL3_Type_FORCE_NS (mpam3 r) == 1#1 && security0 r == SecurityState.SS_Secure) =
        true then
      PARTIDspaceType.PIdSpace_NonSecure else p1 r)
  else p1 r

def sdefltOn (r : Regs) : Bool :=
  (featureAt r .FEAT_MPAMv0p1 || featureAt r .FEAT_MPAMv1p1) && _get_MPAMIDR_EL1_Type_HAS_SDEFLT
      (mpamidr r) == 1#1

def sdeflt (r : Regs) : Bool :=
  _get_MPAM3_EL3_Type_SDEFLT (mpam3 r) == 1#1 && security0 r == SecurityState.SS_Secure

/-- The MPAM information of a general-purpose data access at EL0. -/
def mpamGPR0 (r : Regs) : MPAMinfo :=
  if defaultFirst r then defaultInfo (p0 r)
  else if sdefltOn r && sdeflt r then defaultInfo (p2 r)
  else if !mpamEnabled r then defaultInfo (p2 r)
  else genMpam0 r (p2 r)

def mpamGPR0Sites (r : Regs) : List Nat :=
  768 :: security0Sites r ++
    (if defaultFirst r then [746]
     else p1Sites r ++
       (if sdefltOn r && sdeflt r then [746] else
           if !mpamEnabled r then [746] else genMpam0Sites r))

end IsaWitness.Std.Mem
