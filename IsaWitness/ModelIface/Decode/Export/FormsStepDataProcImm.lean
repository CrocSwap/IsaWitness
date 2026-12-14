/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.DataProcImmStep

/-!
# [X] ModelIface.Decode export: `step` theorems for the 17 `DataProcImm` forms (D934 / D937)

Re-exports the 17 certified `__DecodeA64` step theorems for `AddSubImm` (4), `AddressRelative` (2),
`MoveWide` (3), `Extract` (1), `LogicalImm` (4), and `Bitfield` (3).
-/

@[expose] public section
namespace IsaWitness.Export.FormsStep.DataProcImm

export IsaWitness.ModelIface.Decode.FormsStep.DataProcImm
  (step_add step_adds step_sub step_subs
   step_adr step_adrp
   step_movk step_movn step_movz
   step_extr
   step_and_imm step_ands_imm step_eor_imm step_orr_imm
   step_bfm step_sbfm step_ubfm)

end IsaWitness.Export.FormsStep.DataProcImm
