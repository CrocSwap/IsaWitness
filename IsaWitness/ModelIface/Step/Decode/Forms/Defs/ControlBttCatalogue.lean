/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchBtt
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemSelectedBtt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.System IsaWitness.Std.Forms.Branch

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Access prechecks for these three system instructions return at their tagged decoder state. -/
structure BranchSystemAccessScope (context : State → Prop) : Prop where
  mrs : ∀ (x : Mrs.Fields) (s : State), context s →
    let t := {s with regs := Register.SEE.set Mrs.form.seeIndex s.regs}
    Mrs.access x t = .ok () t
  msr : ∀ (x : Msr.Fields) (s : State), context s →
    let t := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
    Msr.access x t = .ok () t
  sys : ∀ (x : Sys.Fields) (s : State), context s →
    let t := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
    Sys.access x t = .ok () t

@[expose] def systemRegisterBranchForms {context : State → Prop}
    (bti : BranchBtiScope context) (access : BranchSystemAccessScope context) :
    List (BranchDecodeForm context) := [
  { form := Mrs.form
    fields := Mrs.Fields
    encode := Mrs.encode
    cfg := fun _ _ => True
    keeps := fun _ _ _ x s ready step latch configured _ =>
      mrs_btt x s ready step (bti [] s ready step.off latch configured) (access.mrs x s configured)
          },
  { form := Msr.form
    fields := Msr.Fields
    encode := Msr.encode
    cfg := fun _ _ => True
    keeps := fun _ _ _ x s ready step latch configured _ =>
      msr_btt x s ready step (bti [] s ready step.off latch configured) (access.msr x s configured)
          },
  { form := Sys.form
    fields := Sys.Fields
    encode := Sys.encode
    cfg := fun _ _ => True
    keeps := fun _ _ _ x s ready step latch configured _ =>
      sys_btt x s ready step (bti [] s ready step.off latch configured) (access.sys x s configured)
          }
]

@[expose] def branchInstructionForms {context : State → Prop}
    (bti : BranchBtiScope context)
    (gcsOff : ∀ s, context s → featureAt s.regs .FEAT_GCS = false) :
    List (BranchDecodeForm context) := [
  scopedBranchForm B.form B.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      b_btt (real := real) x s ready step (bti [] s ready step.off latch configured) ns),
  scopedBranchForm BL.form BL.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      bl_btt (real := real) x s ready step (bti [] s ready step.off latch configured) ns
          (gcsOff s configured)),
  scopedBranchForm BCond.form BCond.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      bcond_btt (real := real) x s ready step (bti [] s ready step.off latch configured) ns),
  scopedBranchForm CBZ.form CBZ.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      cbz_btt (real := real) x s ready step (bti [] s ready step.off latch configured) ns),
  scopedBranchForm CBNZ.form CBNZ.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      cbnz_btt (real := real) x s ready step (bti [] s ready step.off latch configured) ns),
  scopedBranchForm TBZ.form TBZ.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      tbz_btt (real := real) x s ready step (bti [] s ready step.off latch configured) ns),
  scopedBranchForm TBNZ.form TBNZ.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      tbnz_btt (real := real) x s ready step (bti [] s ready step.off latch configured) ns),
  scopedBranchForm BR.form BR.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      br_btt (real := real) x s ready step (bti [4007] s ready step.off latch configured) ns),
  scopedBranchForm BLR.form BLR.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      blr_btt (real := real) x s ready step (bti [4005] s ready step.off latch configured) ns
          (gcsOff s configured)),
  scopedBranchForm RET.form RET.encode (fun _ s => NonSecureCycle s.regs)
    (fun real _ x s ready step latch configured ns =>
      ret_btt (real := real) x s ready step (bti [4009] s ready step.off latch configured) ns
          (gcsOff s configured))
]

end IsaWitness.Std.UserView.Decode
end
