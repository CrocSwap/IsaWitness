/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
open Forms.System.Udf

set_option autoImplicit false

/-- The UDF word either trips actual end-of-decode BTI or raises the
architectural Undefined exception, for the enclosing cycle to handle. -/
theorem udf_decodeOutcomes {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) :
    let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set form.seeIndex s.regs}
    let action := (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit)
    (TakenBtiEdge after → NoME action s) ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after : State := {s with regs := Register.SEE.set form.seeIndex s.regs}
  let undefined : SailM Unit := sailThrow (.Error_Undefined ())
  let instr := __DecodeA64 (real := real) (BitVec.toNat s.regs._PC) (encode x)
  let enabled := featureAt s.regs .FEAT_BTI
  have decoded : instr s = (EodCases.eodW enabled (.raise (fun _ => .Error_Undefined ()))).run
      after :=
    decode_eq enabled real x _ s ready rfl
  have split : EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => undefined) after =
      (EodCases.eodW enabled (.raise (fun _ => .Error_Undefined ()))).run after :=
    EodCases.eod_bind enabled undefined _ after rfl ready.aarch64 ready.aa64el0 rfl
  have dispatch : instr s = EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => undefined) after :=
    decoded.trans split.symm
  have checked := scalarOutcome_of_ok_or_undefined (body := undefined) (s := after)
      ⟨after, Or.inr rfl⟩
  exact ⟨fun taken => noME_a64_bti_at (body := fun _ => undefined) (sites := []) x s ready off dispatch
      ⟨checked.1, checked.2.1⟩ ((takenBtiEdge_iff after).1 taken),
    fun btt => noSError_a64_bti_at (body := fun _ => undefined) (sites := []) x s ready off btt
        dispatch
      (fun _ => ⟨checked.2.2, checked.2.1⟩)⟩

end IsaWitness.Std.UserView.Decode
end
