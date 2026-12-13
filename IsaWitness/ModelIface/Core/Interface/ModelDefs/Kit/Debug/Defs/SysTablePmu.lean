/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormClass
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
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Debug.Defs.SysTablePmu` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.SysTable
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
def pmuNum (r : Regs) : Int := Register.NUM_PMU_COUNTERS.get r

def pmuHpmn (r : Regs) : Int := (_get_MDCR_EL2_Type_HPMN (Register.MDCR_EL2.get r)).toNat

def pmuConstrained (r : Regs) : Bool :=
  el2At r && ((pmuHpmn r >b pmuNum r) ||
    (!featureAt r .FEAT_HPMN0 && pmuHpmn r == 0))

def pmuAccessibleSites (r : Regs) : List Nat :=
  [501] ++ el2Sites r ++ (if pmuConstrained r then [496, 499] else [])

def pmuMaskSites (r : Regs) : List Nat := 502 :: pmuAccessibleSites r

end IsaWitness.Std.SysTable
