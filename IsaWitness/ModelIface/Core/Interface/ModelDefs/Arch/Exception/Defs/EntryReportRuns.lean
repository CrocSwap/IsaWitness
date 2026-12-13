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
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.EntryReportRuns` that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
/-- Exception classes covered by the ordinary EL0 reporting proof. -/
def EntryReportKind (kind : Exception) : Prop :=
  kind = .Exception_SupervisorCall ∨ kind = .Exception_Uncategorized ∨
  kind = .Exception_InstructionAbort ∨ kind = .Exception_SError ∨
  kind = .Exception_BranchTarget ∨ kind = .Exception_DataAbort ∨ kind = .Exception_SPAlignment ∨
        kind = .Exception_AdvSIMDFPAccessTrap ∨ kind = .Exception_FPTrappedException ∨
        kind = .Exception_SoftwareBreakpoint ∨ kind = .Exception_PACFail ∨
      kind = .Exception_PACTrap ∨ kind = .Exception_SystemRegisterTrap ∨ kind = .Exception_WFxTrap

end IsaWitness.Std.Exception
