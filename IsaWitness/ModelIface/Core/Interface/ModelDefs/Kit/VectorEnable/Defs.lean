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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.VectorEnable.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.VectorEnable
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
def secureBelow (r : Regs) : Bool :=
  if hasEL3 r then
    _get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get r)) == 0#1
  else !(hasEL2 r && !secureEL2 r)

def el0A32 (r : Regs) : Bool :=
  let secure := secureBelow r
  let scr := Register.SCR_EL3.get r
  let hcr := Register.HCR_EL2.get r
  let below := hasEL3 r && (!secure || !secureEL2 r || _get_SCR_EL3_Type_EEL2 scr == 0#1) &&
    _get_SCR_EL3_Type_RW scr == 0#1
  let atEl1 := hasEL2 r && (!secure || (secureEL2 r && _get_SCR_EL3_Type_EEL2 scr == 1#1)) &&
    !(featureAt r .FEAT_VHE && hostBits r) && _get_HCR_EL2_Type_RW hcr == 0#1
  featureAt r .FEAT_AA32EL0 && (below || atEl1 || r.PSTATE.nRW == 1#1)

def el0Sites (r : Regs) : List Nat :=
  (if hasEL3 r then [490, 487, 488] else [487, 488]) ++
    (if featureAt r .FEAT_AA32EL0 then [8] else [])

def askEL0Mode (k : Bool → Prog) : Prog :=
  let after := SimdAccess.testRegs (fun r => featureAt r .FEAT_AA32EL0)
    (.bump 8 (SimdAccess.testRegs el0A32 (k true) (k false))) (k false)
  SimdAccess.testRegs hasEL3 (.bump 490 (BtiStep.bumps [487, 488] after)) (BtiStep.bumps [487, 488]
      after)

def el1Blocked (stream : Bool) (r : Regs) : Bool :=
  let c := Register.CPACR_EL1.get r
  (if stream then _get_CPACR_EL1_Type_SMEN c else _get_CPACR_EL1_Type_ZEN c) != 3#2

def el2Blocked (stream : Bool) (r : Regs) : Bool :=
  let c := Register.CPTR_EL2.get r
  if el2TrapUsesFpen r then
    let en := if stream then _get_CPTR_EL2_Type_SMEN c else _get_CPTR_EL2_Type_ZEN c
    (Sail.BitVec.extractLsb en 0 0 == 0#1) || (en == 1#2 && _get_HCR_EL2_Type_TGE
        (Register.HCR_EL2.get r) == 1#1)
  else (if stream then _get_CPTR_EL2_Type_TSM c else _get_CPTR_EL2_Type_TZ c) == 1#1

def el3Blocked (stream : Bool) (r : Regs) : Bool :=
  let c := Register.CPTR_EL3.get r
  (if stream then _get_CPTR_EL3_Type_ESM c else _get_CPTR_EL3_Type_EZ c) == 0#1

def enabledPlan (stream : Bool) (r : Regs) : Bool × List Nat :=
  let sites := (if stream then 621 else 620) :: el0Sites r
  if el0A32 r then (false, sites)
  else if !hostAt r && el1Blocked stream r then (false, sites ++ hostSites r)
  else (!(el2At r && el2Blocked stream r) && !(hasEL3 r && el3Blocked stream r),
    sites ++ hostSites r ++ el2Sites r)

def queryMode (stream : Bool) (k : Bool → Prog) : Prog :=
  let checkEL3 := SimdAccess.testRegs (fun r => hasEL3 r && el3Blocked stream r) (k false) (k true)
  let checkEL2 := askEL2 fun active =>
    if active then SimdAccess.testRegs (el2Blocked stream) (k false) checkEL3 else checkEL3
  let checkEL1 := askHost fun host =>
    if host then checkEL2 else SimdAccess.testRegs (el1Blocked stream) (k false) checkEL2
  .bump (if stream then 621 else 620) (askEL0Mode fun a32 => if a32 then k false else checkEL1)

def askEnabled (k : Bool → Prog) : Prog :=
  SimdAccess.testRegs streaming (queryMode true k)
    (SimdAccess.testRegs (fun r => featureAt r .FEAT_SVE) (queryMode false k) (k false))

def stateReads : List Loc := [.pstate .nRW]

end IsaWitness.Std.VectorEnable
