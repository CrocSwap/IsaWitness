/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.FormsStep.DataProcImm

/-!
# [X] Release export: `FormData.Step` for all 17 `DataProcImm` forms (D934 / D937)
-/

@[expose] public section
namespace IsaWitness.Release.Export.FormsStepDataProcImm

export IsaWitness.Release.FormsStep.DataProcImm
  (step_add_data step_adds_data step_sub_data step_subs_data
   step_adr_data step_adrp_data
   step_movk_data step_movn_data step_movz_data
   step_extr_data
   step_and_imm_data step_ands_imm_data step_eor_imm_data step_orr_imm_data
   step_bfm_data step_sbfm_data step_ubfm_data)

end IsaWitness.Release.Export.FormsStepDataProcImm
