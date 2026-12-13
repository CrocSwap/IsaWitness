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

theorem pure_bind_at {α β : Type} (a : α) (f : α → SailM β) (s : State) :
    (pure a >>= f) s = f a s := rfl

theorem bind_assoc_at {α β γ : Type} (m : SailM α) (f : α → SailM β) (g : β → SailM γ) (s : State) :
    ((m >>= f) >>= g) s = (m >>= fun a => f a >>= g) s := by
  simp only [bind, EStateM.bind]
  cases m s <;> rfl

theorem ite_bind_at {α β : Type} (c : Prop) [Decidable c] (a b : SailM α) (f : α → SailM β)
    (s : State) :
    ((if c then a else b) >>= f) s = (if c then (a >>= f) s else (b >>= f) s) := by
  split <;> rfl

/-- Extended direct EL0-Undefined checker handling nested feature/register binds and `HaveEL`. -/
elab "#system_el0_undefined_ext " handler:ident : command => do
  let name := mkIdent (.mkSimple (handler.getId.getString! ++ "_el0"))
  elabCommand (← `(command|
    set_option maxHeartbeats 250000 in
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
      have haveElBind {β : Type} (e : BitVec 2) (rest : Bool → SailM β) :
          (HaveEL e >>= rest) s = rest (haveEL s.regs e) s :=
        Regime.bind_okS (Regime.haveEL_run e s)
      unfold $handler
      simp only [bind_assoc_at, pure_bind_at, ite_bind_at, readBind, featureBind, haveElBind,
                 ite_self,
        Regime.bind_okS (edscr_read_run s), Std.pstate_get, atEl0,
        show ((0#2 : BitVec 2) == EL0) = true from rfl, ↓reduceIte] <;> rfl))

end IsaWitness.Std.UserView.Decode.SystemEl0Undefined
end
