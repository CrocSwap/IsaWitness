/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.SysReg.Defs.SystemAliasBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SystemBarrierNoME
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemControlNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.System
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- Architectural entry outcomes for BRK and SVC at their actual decoder cuts. -/
structure SystemExceptionNoMEScope (context : State → Prop) : Prop where
  breakpoint : ∀ (x : Brk.Fields) (s : State), UserReady Brk.form s → Debug.Off s →
    ThisInstrA64 s.regs → context s →
    let t := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
    let u := if featureAt t.regs .FEAT_BTI then
      {t with regs := Register.BTypeCompatible.set true t.regs} else t
    NoME (AArch64_SoftwareBreakpoint x.imm16) u ∧ NoSee (AArch64_SoftwareBreakpoint x.imm16 u)
  supervisorCall : ∀ (x : Svc.Fields) (s : State), UserReady Svc.form s → Debug.Off s →
    ThisInstrA64 s.regs → context s → NonSecureCycle s.regs →
    let after := {s with regs := Register.SEE.set Svc.form.seeIndex s.regs}
    ∃ final, execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16 after =
      .error (.User (.Error_ExceptionTaken ())) final

set_option maxHeartbeats 2000000 in
private theorem svc_noME {real : Type} [SailReal real] (x : Svc.Fields) (s : State)
    (ready : UserReady Svc.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge {s with regs := Register.SEE.set Svc.form.seeIndex s.regs})
    (entry : let after := {s with regs := Register.SEE.set Svc.form.seeIndex s.regs}
      ∃ final, execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16 after =
        .error (.User (.Error_ExceptionTaken ())) final) :
    NoME (__DecodeExecute (real := real) .__A64 (Svc.encode x)) s := by
  refine noME_a64_bti_at
      (body := fun y : Svc.Fields => execute_aarch64_instrs_system_exceptions_runtime_svc y.imm16)
    (sites := []) x s ready off
        (Svc.decode_eq real x s.regs._PC.toNat s (BtiStep.ready_see Svc.form s ready))
    ?_ ((takenBtiEdge_iff _).1 taken)
  let after : State := {s with regs := Register.SEE.set Svc.form.seeIndex s.regs}
  change NoME (execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16) after ∧
    NoSee (execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16 after)
  obtain ⟨final, result⟩ := entry
  refine ⟨noME_iff.2 ?_, ?_⟩
  · intro err t failed
    rw [result] at failed
    cases failed
    exact ⟨_, rfl⟩
  · rw [result]
    rfl

/-- The checked barrier and synchronous exception rows exclude raw decoder model errors. -/
theorem exceptionForms_noModelError {context : State → Prop}
    (execution : SystemExceptionBranchScope context)
    (checked : SystemExceptionNoMEScope context) :
    ∀ row ∈ exceptionBranchForms execution, row.NoModelError := by
  unfold exceptionBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg _
    exact dmb_noME (real := real) x s ready off
        (execution.bti [4096, 4097] s ready off latch cfg)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg _
    exact brk_noME (real := real) x s ready off
      (checked.breakpoint x s ready off latch cfg)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg _
    exact (udf_decodeOutcomes (real := real) x s ready off).1
        (execution.bti [] s ready off latch cfg)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg ns
    exact svc_noME (real := real) x s ready off (execution.bti [] s ready off latch cfg)
      (checked.supervisorCall x s ready off latch cfg ns)) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
