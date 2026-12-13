/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.ControlBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemExceptionBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetryProofs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTable
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SysTableCore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SysTableCore.Defs
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

structure SystemExceptionBranchScope (context : State → Prop) : Prop where
  bti : BranchBtiScope context
  breakpoint : ∀ (x : Brk.Fields) (s : State), UserReady Brk.form s → StepReady s →
    ThisInstrA64 s.regs → context s →
    let t := {s with regs := Register.SEE.set Brk.form.seeIndex s.regs}
    let u := if featureAt t.regs .FEAT_BTI then
      {t with regs := Register.BTypeCompatible.set true t.regs} else t
    NoSee (AArch64_SoftwareBreakpoint x.imm16 u)
  supervisorCall : ∀ (x : Svc.Fields) (s : State), UserReady Svc.form s → StepReady s →
    ThisInstrA64 s.regs → context s → NonSecureCycle s.regs →
    let after := {s with regs := Register.SEE.set Svc.form.seeIndex s.regs}
    ∃ final, execute_aarch64_instrs_system_exceptions_runtime_svc x.imm16 after =
      .error (.User (.Error_ExceptionTaken ())) final

structure SystemAliasBranchScope (context authConfiguration : State → Prop) : Prop where
  bti : BranchBtiScope context
  compatibleBranch : ∀ (x : BTI.Fields) (s : State), UserReady BTI.form s → StepReady s →
    ThisInstrA64 s.regs → context s →
    let t := bumpState 4011 {s with regs := Register.SEE.set BTI.form.seeIndex s.regs}
    TakenBtiEdge {t with regs := Register.BTypeCompatible.set (BTI.compatible x.hint t.regs) t.regs}
  hintCall : ∀ (x : Hint.Fields) (s : State), UserReady Hint.form s → StepReady s →
    ThisInstrA64 s.regs → context s → ∀ op, Hint.kind x.CRm x.op2 = .call op →
    NoSee (execute_aarch64_instrs_system_hints op
      (bumpState 4018 {s with regs := Register.SEE.set Hint.form.seeIndex s.regs}))
  msrImmediateBody : ∀ (x : MsrImmediate.Fields) (s : State), UserReady MsrImmediate.form s →
    StepReady s → ThisInstrA64 s.regs → context s →
    NoSee ((do __ArmCertEndOfDecode (); MsrImmediate.body x : SailM Unit)
      {s with regs := Register.SEE.set MsrImmediate.form.seeIndex s.regs})
  authBti : BranchBtiScope authConfiguration
  authenticate : ∀ {form : Form} (s : State) (keyA : Bool) (mode : PacHint.Mode),
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → authConfiguration s →
    NoSee ((PacHint.program keyA mode).run {s with regs := Register.SEE.set form.seeIndex s.regs})

/-- Selected barrier and synchronous exception forms under architectural entry conditions. -/
@[expose] def exceptionBranchForms {context : State → Prop}
    (execution : SystemExceptionBranchScope context) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Dmb.form Dmb.encode (fun _ _ => True)
    (fun real _ x s ready step latch configured _ => dmb_btt (real := real) x s ready step
      (execution.bti [4096, 4097] s ready step.off latch configured)),
  scopedBranchForm Brk.form Brk.encode (fun _ _ => True)
    (fun real _ x s ready step latch configured _ => brk_btt (real := real) x s ready step
      (execution.breakpoint x s ready step latch configured)),
  scopedBranchForm Udf.form Udf.encode (fun _ _ => True)
    (fun real _ x s ready step latch configured _ => udf_btt (real := real) x s ready step
      (execution.bti [] s ready step.off latch configured)),
  scopedBranchForm Svc.form Svc.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured security => svc_btt (real := real) x s ready step
      (execution.bti [] s ready step.off latch configured)
      (execution.supervisorCall x s ready step latch configured security))
]

/-- Selected hint and system aliases under architectural access and exception conditions. -/
@[expose] def aliasBranchForms {context authConfiguration : State → Prop}
    (execution : SystemAliasBranchScope context authConfiguration) : List (BranchDecodeForm context)
        :=
      [
  scopedBranchForm BTI.form BTI.encode (fun _ _ => True)
    (fun real _ x s ready step latch configured _ => bti_btt (real := real) x s ready step step.off
      (execution.compatibleBranch x s ready step latch configured)),
  scopedBranchForm Hint.form Hint.encode (fun _ _ => True)
    (fun real _ x s ready step latch configured _ => hint_btt (real := real) x s ready step step.off
      (execution.bti [4018] s ready step.off latch configured)
      (execution.hintCall x s ready step latch configured)),
  scopedBranchForm MsrImmediate.form MsrImmediate.encode (fun _ _ => True)
    (fun real _ x s ready step latch configured _ =>
      msrImmediate_btt (real := real) x s ready step step.off
        (fun _ => execution.msrImmediateBody x s ready step latch configured)),
  scopedBranchForm Autia.form Autia.encode (fun _ s => authConfiguration s)
    (fun real _ x s ready step latch _ auth => autia_btt (real := real) x s ready step step.off
      (execution.authBti [] s ready step.off latch auth)
      (fun mode _ => execution.authenticate s true mode ready step.off latch auth)),
  scopedBranchForm Autib.form Autib.encode (fun _ s => authConfiguration s)
    (fun real _ x s ready step latch _ auth => autib_btt (real := real) x s ready step step.off
      (execution.authBti [] s ready step.off latch auth)
      (fun mode _ => execution.authenticate s false mode ready step.off latch auth))
]

end IsaWitness.Std.UserView.Decode
end
