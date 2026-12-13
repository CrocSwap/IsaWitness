/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Lean Elab Command
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode.SystemEl0Undefined

/-- Check a system-register leaf whose actual EL0 branch reaches Undefined
after reading registers. The check uses the live PSTATE and original action. -/
elab "#system_el0_undefined " handler:ident : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_el0"))
  elabCommand (← `(command|
    set_option maxHeartbeats 160000 in
    theorem $name (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
        (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (s : State)
        (atEl0 : s.regs.PSTATE.EL = 0#2) :
        $handler el op0 op1 crn op2 crm t s =
          .error (.User (.Error_Undefined ())) s := by
      have readBind {α β : Type} (reg : RegisterRef Regs α) (rest : α → SailM β) :
          (readReg reg >>= rest) s = rest (reg.get s.regs) s := rfl
      have featureBind {β : Type} (feature : Feature) (rest : Bool → SailM β) :
          (IsFeatureImplemented feature >>= rest) s = rest (featureAt s.regs feature) s :=
        Regime.bind_okS (feature_run feature s)
      unfold $handler
      simp only [readBind, featureBind, ite_self, Regime.bind_okS (edscr_read_run s),
                 Std.pstate_get, atEl0,
        show ((0#2 : BitVec 2) == EL0) = true from rfl, ↓reduceIte] <;> rfl))

end IsaWitness.Std.UserView.Decode.SystemEl0Undefined
end
