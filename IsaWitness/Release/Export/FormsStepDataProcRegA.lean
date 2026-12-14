/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.DataProcRegA

/-!
# [X] Release export: `FormData.Step` for 20 `DataProcReg` Part A forms (D934 / D937)
-/

@[expose] public section
namespace IsaWitness.Release.Export.FormsStepDataProcRegA

export IsaWitness.Release.FormsStep.DataProcRegA
  (step_adc_data step_adcs_data step_sbc_data step_sbcs_data
   step_add_shift_data step_adds_shift_data step_sub_shift_data step_subs_shift_data
   step_add_ext_data step_adds_ext_data step_sub_ext_data step_subs_ext_data
   step_and_shift_data step_ands_shift_data step_bic_shift_data step_bics_shift_data
   step_eon_shift_data step_eor_shift_data step_orn_shift_data step_orr_shift_data)

end IsaWitness.Release.Export.FormsStepDataProcRegA
