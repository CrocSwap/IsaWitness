/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
set_option autoImplicit false

/-- The register locations `UserReady` reads. -/
@[expose] def readyLocs : List Loc :=
  [.pstate .EL, .pstate .nRW, .field .FeatureImpl, .bInt .SEE,
    .bInt .__max_implemented_sveveclen, .bInt .__max_implemented_smeveclen,
    .bBitVec_64 .SCR_EL3, .bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS,
    .bInt .__num_ctx_breakpoints, .bInt .NUM_PMU_COUNTERS, .bInt .__supported_pa_size,
    .bBitVec_64 .DCZID_EL0, .bBitVec_64 .BRBIDR0_EL1, .bBitVec_64 .MAIR_EL1,
    .bBitVec_64 .MAIR_EL2, .bBitVec_64 .HCR_EL2, .bBitVec_32 .SCR, .bBitVec_64 .GPCCR_EL3]

end IsaWitness.Forms.TwoRun
