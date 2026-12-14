/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.DataProcRegAStep

/-!
# [X] ModelIface.Decode export: `step` theorems for 20 `DataProcReg` Part A forms (D934 / D937)

Re-exports the 20 certified `__DecodeA64` step theorems for `AddSubCarry` (4), `AddSubShift` (4),
`AddSubExtend` (4), and `LogicalShift` (8).
-/

@[expose] public section
namespace IsaWitness.Export.FormsStep.DataProcRegA

export IsaWitness.ModelIface.Decode.FormsStep.DataProcRegA
  (step_adc step_adcs step_sbc step_sbcs
   step_add_shift step_adds_shift step_sub_shift step_subs_shift
   step_add_ext step_adds_ext step_sub_ext step_subs_ext
   step_and_shift step_ands_shift step_bic_shift step_bics_shift
   step_eon_shift step_eor_shift step_orn_shift step_orr_shift)

end IsaWitness.Export.FormsStep.DataProcRegA
