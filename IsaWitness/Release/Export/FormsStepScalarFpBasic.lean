/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.ScalarFpBasicA
public import IsaWitness.Release.FormsStep.ScalarFpBridgeAddSub
public import IsaWitness.Release.FormsStep.ScalarFpBridgeMulDiv
public import IsaWitness.Release.FormsStep.ScalarFpBridgeMulAdd

/-! # `Release.Export.FormsStepScalarFpBasic`: ScalarFP Batch 1a release exports -/

@[expose] public section
set_option autoImplicit false

namespace IsaWitness.Release.Export.FormsStepScalarFpBasic
open IsaWitness.Release.FormsStep.ScalarFpBasicA

abbrev step_fcsel := @step_fcsel_form
abbrev step_fmovImm := @step_fmovImm_form
abbrev step_fmov := @step_fmov_form
abbrev step_fabs := @step_fabs_form
abbrev step_fneg := @step_fneg_form
abbrev step_fcmp := @step_fcmp_form
abbrev step_fcmpe := @step_fcmpe_form
abbrev step_fccmp := @step_fccmp_form
abbrev step_fccmpe := @step_fccmpe_form

end IsaWitness.Release.Export.FormsStepScalarFpBasic
