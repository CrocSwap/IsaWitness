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
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Memory.Defs.MemStep` that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.MemStep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep IsaWitness.Std.Regime
set_option autoImplicit false
variable {F : Type}
/-- The readiness facts a memory form's execute uses. -/
structure MemReady (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  nRW : s.regs.PSTATE.nRW = 0#1
  noAArch32Above : noAArch32Above s.regs
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  securityEncoding : SecurityEncodingValid s.regs
  implementationParameters : ImplementationParametersWellFormed s.regs

end IsaWitness.Std.MemStep
