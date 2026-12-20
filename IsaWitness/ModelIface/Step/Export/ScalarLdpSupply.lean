/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarLdpSupply

/-!
# D2713 E-IW Part 2 Step Export (`Step.Export.ScalarLdpSupply`)

Exports the non-crossing scalar & pair-quantity dichotomies and full user-register/memory
data-abort projections (for arbitrary EL1/EL2 targets) for `Release export`.
-/

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.ScalarLdpSupply

export IsaWitness.Std.Translate.Proof
  (memRead2_scalar_dichotomy memRead2_pairQuantity_dichotomy
   memSet2_scalar_dichotomy memSet2_pairQuantity_dichotomy
   SavedUserSpsr savedUserSpsr_of_reads AbortUserProjection AbortUserProjectionReady
   dataAbort_entry_projection abortUserProjection_through_userEnd)

end IsaWitness.ModelIface.Step.Export.ScalarLdpSupply
