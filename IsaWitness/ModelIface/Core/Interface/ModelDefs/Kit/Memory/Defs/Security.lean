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
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.Security` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Mem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false
/-- The `SCR_EL3.{NSE, NS}` pair the model decodes under FEAT_RME. -/
def nseNS (r : Regs) : BitVec 2 := _get_SCR_EL3_Type_NSE (Register.SCR_EL3.get r) +++
    effectiveSCR_EL3_NS r

/-- `SecurityStateAtEL EL0`. -/
def security0 (r : Regs) : SecurityState :=
  if featureAt r .FEAT_RME then
    (if nseNS r = 0b00#2 then .SS_Secure else if nseNS r = 0b01#2 then .SS_NonSecure else .SS_Realm)
  else if !haveEL r EL3 then .SS_Secure
  else if _get_SCR_EL3_Type_NS (Register.SCR_EL3.get r) == 1#1 then .SS_NonSecure else .SS_Secure

/-- The state after `SecurityStateAtEL EL0`. -/
def security0State (s : State) : State :=
  let s1 := bumpState 503 s
  if featureAt s.regs .FEAT_RME then s1 else if !haveEL s.regs EL3 then s1 else (elUsing EL3 s1).2

end IsaWitness.Std.Mem
