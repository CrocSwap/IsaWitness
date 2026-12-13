/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeCatalogue
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRemainingBtt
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
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- Exact floating-point access entry at the decoder prefix. -/
abbrev BranchFpAccessScope (context : State → Prop) : Prop :=
  ∀ {form : Form} (sites : List Nat) (s : State), UserReady form s →
    Debug.Off s → ThisInstrA64 s.regs → context s →
    FpAccessEdge (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})

/-- The decoder tag retains the control scope for floating-point exception entry. -/
abbrev BranchFpExceptionScope (context : State → Prop) (scope : Regs → Prop) : Prop :=
  ∀ {form : Form} (s : State), UserReady form s →
    Debug.Off s → ThisInstrA64 s.regs → context s →
    scope (Register.SEE.set form.seeIndex s.regs)

@[expose] def fpConversionBranchForms {context : State → Prop} {P : Regs → Prop}
    (bti : BranchBtiScope context) (access : BranchFpAccessScope context)
    (exceptions : FpExceptionEdges P) (exceptionScope : BranchFpExceptionScope context P) :
    List (BranchDecodeForm context) := [
  { form := Fcmp.form
    fields := Fcmp.Fields
    encode := Fcmp.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fcmp_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured)
        exceptions (exceptionScope s ready step.off latch configured) },
  { form := Fcmpe.form
    fields := Fcmpe.Fields
    encode := Fcmpe.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fcmpe_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured)
        exceptions (exceptionScope s ready step.off latch configured) },
  { form := Fccmp.form
    fields := Fccmp.Fields
    encode := Fccmp.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fccmp_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured)
        exceptions (exceptionScope s ready step.off latch configured) },
  { form := Fcvtzs.form
    fields := Fcvtzs.Fields
    encode := Fcvtzs.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fcvtzs_btt (real := real) x s ready step
        (access Fcvtzs.sites s ready step.off latch configured)
        (bti Fcvtzs.sites s ready step.off latch configured)
        exceptions (exceptionScope s ready step.off latch configured) },
  { form := Fcvtzu.form
    fields := Fcvtzu.Fields
    encode := Fcvtzu.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fcvtzu_btt (real := real) x s ready step
        (access Fcvtzu.sites s ready step.off latch configured)
        (bti Fcvtzu.sites s ready step.off latch configured)
        exceptions (exceptionScope s ready step.off latch configured) },
  { form := Fcvt.form
    fields := Fcvt.Fields
    encode := Fcvt.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fcvt_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured)
        exceptions (exceptionScope s ready step.off latch configured) },
  { form := Scvtf.form
    fields := Scvtf.Fields
    encode := Scvtf.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      scvtf_btt (real := real) x s ready step
        (access Scvtf.sites s ready step.off latch configured)
        (bti Scvtf.sites s ready step.off latch configured)
        exceptions (exceptionScope s ready step.off latch configured) },
  { form := Ucvtf.form
    fields := Ucvtf.Fields
    encode := Ucvtf.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      ucvtf_btt (real := real) x s ready step
        (access Ucvtf.sites s ready step.off latch configured)
        (bti Ucvtf.sites s ready step.off latch configured)
        exceptions (exceptionScope s ready step.off latch configured) },
  { form := FmovGen.form
    fields := FmovGen.Fields
    encode := FmovGen.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fmovGen_btt (real := real) x s ready step
        (access FmovGen.sites s ready step.off latch configured)
        (bti FmovGen.sites s ready step.off latch configured) }
]

@[expose] def fpArithmeticBranchForms {context : State → Prop} {P : Regs → Prop}
    (bti : BranchBtiScope context) (access : BranchFpAccessScope context)
    (exceptions : FpExceptionEdges P) (exceptionScope : BranchFpExceptionScope context P) :
    List (BranchDecodeForm context) := [
  { form := Fabs.form
    fields := Fabs.Fields
    encode := Fabs.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fabs_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured) (bti [4107] s ready step.off latch configured)
        (access [4107] s ready step.off latch configured) exceptions
            (exceptionScope s ready step.off latch configured) },
  { form := Fneg.form
    fields := Fneg.Fields
    encode := Fneg.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fneg_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured) (bti [4109] s ready step.off latch configured)
        (access [4109] s ready step.off latch configured) exceptions
            (exceptionScope s ready step.off latch configured) },
  { form := Fadd.form
    fields := Fadd.Fields
    encode := Fadd.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fadd_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured) exceptions
            (exceptionScope s ready step.off latch configured) },
  { form := Fsub.form
    fields := Fsub.Fields
    encode := Fsub.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fsub_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured) exceptions
            (exceptionScope s ready step.off latch configured) },
  { form := Fmul.form
    fields := Fmul.Fields
    encode := Fmul.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fmul_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured) exceptions
            (exceptionScope s ready step.off latch configured) },
  { form := Fdiv.form
    fields := Fdiv.Fields
    encode := Fdiv.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fdiv_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured) exceptions
            (exceptionScope s ready step.off latch configured) },
  { form := Fmadd.form
    fields := Fmadd.Fields
    encode := Fmadd.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fmadd_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured) exceptions
            (exceptionScope s ready step.off latch configured) },
  { form := Fmov.form
    fields := Fmov.Fields
    encode := Fmov.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fmov_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured) (bti [4108] s ready step.off latch configured)
        (access [4108] s ready step.off latch configured) },
  { form := Fcsel.form
    fields := Fcsel.Fields
    encode := Fcsel.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fcsel_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured) },
  { form := FmovImm.form
    fields := FmovImm.Fields
    encode := FmovImm.encode
    cfg := fun _ _ => True
    keeps := fun real _ _ x s ready step latch configured _ =>
      fmovImm_btt (real := real) x s ready step
        (bti [] s ready step.off latch configured)
        (access [] s ready step.off latch configured) }
]

end IsaWitness.Std.UserView.Decode
end
