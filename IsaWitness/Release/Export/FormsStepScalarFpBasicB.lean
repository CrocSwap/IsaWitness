/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpArith
public import IsaWitness.Release.FormsStep.ScalarFpMinMaxNeg

/-! # ScalarFP Batch 1b: release exports (13 Arith/MinMax/NegArith forms) -/

@[expose] public section
set_option autoImplicit false

namespace IsaWitness.Release.Export.FormsStepScalarFpBasicB
open IsaWitness.Release.FormsStep.ScalarFpArith
open IsaWitness.Release.FormsStep.ScalarFpMinMaxNeg

abbrev step_fadd := @step_fadd_form
abbrev step_fsub := @step_fsub_form
abbrev step_fmul := @step_fmul_form
abbrev step_fdiv := @step_fdiv_form
abbrev step_fmadd := @step_fmadd_form
abbrev step_fmax := @step_fmax_form
abbrev step_fmaxnm := @step_fmaxnm_form
abbrev step_fmin := @step_fmin_form
abbrev step_fminnm := @step_fminnm_form
abbrev step_fmsub := @step_fmsub_form
abbrev step_fnmadd := @step_fnmadd_form
abbrev step_fnmsub := @step_fnmsub_form
abbrev step_fnmul := @step_fnmul_form

end IsaWitness.Release.Export.FormsStepScalarFpBasicB
