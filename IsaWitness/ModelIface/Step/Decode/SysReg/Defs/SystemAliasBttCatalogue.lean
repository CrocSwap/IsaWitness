/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.ControlBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemExceptionBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SeeRetryProofs
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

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
    (execution : SystemAliasBranchScope context authConfiguration) : List
        (BranchDecodeForm context) := [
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
