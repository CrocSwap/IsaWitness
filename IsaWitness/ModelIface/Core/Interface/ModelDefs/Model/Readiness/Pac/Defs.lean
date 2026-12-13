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
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Model.Readiness.Pac.Defs` that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
/-- The translation control register of the EL0 regime. -/
def el0Tcr (r : Regs) : BitVec 64 :=
  if SimdAccess.hostAt r then Register.TCR_EL2.get r else Register.TCR_EL1.get r

/-- (v2.5, census atom `pacTxSZ`) The EL0 regime's T0SZ and T1SZ are at least 10. -/
def PacTxSZWellFormed (r : Regs) : Prop :=
  10 ≤ ((el0Tcr r).extractLsb' 0 6).toNat ∧ 10 ≤ ((el0Tcr r).extractLsb' 16 6).toNat

end IsaWitness.Std
