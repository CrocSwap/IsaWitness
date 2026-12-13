/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.FpBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpEffectNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpMoveNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarFpRoundedNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Forms.ScalarFP IsaWitness.Std.SimdAccess
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem fpConversionForms_noModelError {context : State → Prop} {P : Regs → Prop}
    (bti : BranchBtiScope context) (access : BranchFpAccessScope context)
    (exceptions : FpExceptionEdges P) (exceptionScope : BranchFpExceptionScope context P) :
    ∀ row ∈ fpConversionBranchForms bti access exceptions exceptionScope, row.NoModelError := by
  unfold fpConversionBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fcmp_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fcmpe_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fccmp_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fcvtzs_noME (real := real) x s ready off
      (access Fcvtzs.sites s ready off latch configured)
      (bti Fcvtzs.sites s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fcvtzu_noME (real := real) x s ready off
      (access Fcvtzu.sites s ready off latch configured)
      (bti Fcvtzu.sites s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fcvt_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact scvtf_noME (real := real) x s ready off
      (access Scvtf.sites s ready off latch configured)
      (bti Scvtf.sites s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact ucvtf_noME (real := real) x s ready off
      (access Ucvtf.sites s ready off latch configured)
      (bti Ucvtf.sites s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fmovGen_noME (real := real) x s ready off
      (access FmovGen.sites s ready off latch configured)
      (bti FmovGen.sites s ready off latch configured)) ?_
  intro row present
  exact (List.not_mem_nil present).elim

theorem fpArithmeticForms_noModelError {context : State → Prop} {P : Regs → Prop}
    (bti : BranchBtiScope context) (access : BranchFpAccessScope context)
    (exceptions : FpExceptionEdges P) (exceptionScope : BranchFpExceptionScope context P) :
    ∀ row ∈ fpArithmeticBranchForms bti access exceptions exceptionScope, row.NoModelError := by
  unfold fpArithmeticBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fabs_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (bti [4107] s ready off latch configured)
      (access [4107] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fneg_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (bti [4109] s ready off latch configured)
      (access [4109] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fadd_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fsub_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fmul_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fdiv_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fmadd_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)
      exceptions (exceptionScope s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fmov_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (bti [4108] s ready off latch configured)
      (access [4108] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fcsel_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch configured _
    exact fmovImm_noME (real := real) x s ready off
      (bti [] s ready off latch configured)
      (access [] s ready off latch configured)) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
