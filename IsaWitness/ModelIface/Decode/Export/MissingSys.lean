/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.MissingSys.Core
public import IsaWitness.ModelIface.Decode.MissingSys.MsrImm

/-!
# [X] ModelIface.Decode export: `step` theorems for the 11 `MissingSys` System forms (D909)

Re-exports the 11 `__DecodeA64 = Prog.run` step equations (`dcps1/2/3`, `wfet`, `wfit`, `sys`,
`sysl`, `sysp`, `mrs`, `msr_reg`, `msr_imm`) for `Release` to close `MissingSysStep` /
`MissingSysValid`.
-/

@[expose] public section
set_option autoImplicit false

namespace IsaWitness.Export.MissingSys

export IsaWitness.ModelIface.Decode.MissingSys
  (step_dcps1 step_dcps2 step_dcps3 step_wfet step_wfit
   step_sys step_sysl step_sysp step_mrs step_msr)

export IsaWitness.ModelIface.Decode.MissingSys.MsrImm (step_msr_imm)

end IsaWitness.Export.MissingSys
