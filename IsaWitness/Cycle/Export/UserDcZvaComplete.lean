/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Cache.ZeroLastWrite
public import IsaWitness.Cycle.Proof.User.Cache.ZeroPrefixImage
public import IsaWitness.Cycle.Proof.User.Cache.ZeroPrefixImageV3
public import IsaWitness.Cycle.Proof.User.Cache.ZeroVisibleBridge
public import IsaWitness.Cycle.Proof.User.Cache.DcZeroScopeKit
public import IsaWitness.Cycle.Proof.User.Cache.DcZvaFrameKit
public import IsaWitness.Cycle.Proof.User.Cache.L3BDcZvaSummary

/-!
# [X] User Lane L3B (`M7 DcZvaV3`) completion Cycle exports (D1144)

Exports `ZeroLastWrite`, `ZeroPrefixImage`, `ZeroPrefixImageV3`, `ZeroVisibleBridge`,
`DcZeroScopeKit`, `DcZvaFrameKit`, and `L3BDcZvaSummary`.
-/

namespace IsaWitness.Cycle.Export.UserDcZvaComplete
open IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Cache (
  lastWrite_nil lastWrite_cons lastWrite_append lastWrite_none_of_not_mem
  lastWrite_some_zero_of_mem lastWrite_zeroLog
  ZeroPrefixFrame zeroCut_writes_prefix zero_prefix_image
  zero_prefix_image_in zero_prefix_image_out
  ZeroPrefixCutV3 zero_prefix_imageV3 zero_full_imageV3
  zeroImage_outside_mem zeroImage_inside_mem zeroImage_walk_and_code_kept
  DcZeroDescProps dcZeroDescProps_core dcZero_mapped_exists
  ZvaBlockSize zvaBlock_page_fit zvaBlock_same_page zvaBlock_same_64k zvaBlock_nodup
  l3b_zeroPrefix_and_nodup
)
end

end IsaWitness.Cycle.Export.UserDcZvaComplete
