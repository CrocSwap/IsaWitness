/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.L6.L5A.Ld1LanePort
public import IsaWitness.Release.L6.L5A.Ld2LanePort
public import IsaWitness.Release.L6.L5A.Ld3LanePort
public import IsaWitness.Release.L6.L5A.Ld4LanePort
public import IsaWitness.Release.L6.L5A.LdMultPort

/-!
# [X] L6 Lane L5A PR4 (`M3`) exports (D1120)

Exports all 24 real `Forms.SimdStructure` load form ports (`Ld1..Ld4` ×
`{Lane, LanePost, Replicate, ReplicatePost, Mult, MultPost}`): `encode_mask/inj/onto`,
`clearTop`, `schedule`, `structureEntry_*`, and `cycle_*_ec24_form`.
-/

namespace IsaWitness.Release.Export.L6SimdStructL5AP4
open IsaWitness.Release.L6.L5A
set_option autoImplicit false

public section
export IsaWitness.Release.L6.L5A (
  ld1Lane_encode_mask ld1Lane_encode_inj ld1Lane_schedule structureEntry_ld1Lane
  ld1LanePost_encode_mask ld1LanePost_encode_inj ld1LanePost_schedule structureEntry_ld1LanePost
  cycle_ld1LanePost_ec24_form
  ld2Lane_encode_mask ld2Lane_encode_inj ld2Lane_encode_onto ld2Lane_clearTop
  ld2Lane_schedule structureEntry_ld2Lane cycle_ld2Lane_ec24_form
  ld2LanePost_encode_inj ld2Replicate_encode_inj ld2ReplicatePost_encode_inj
  ld3Lane_encode_mask ld3Lane_encode_inj ld3Lane_encode_onto ld3Lane_clearTop
  ld3Lane_schedule structureEntry_ld3Lane cycle_ld3Lane_ec24_form
  ld3LanePost_encode_inj ld3Replicate_encode_inj ld3ReplicatePost_encode_inj
  ld4Lane_encode_mask ld4Lane_encode_inj ld4Lane_encode_onto ld4Lane_clearTop
  ld4Lane_schedule structureEntry_ld4Lane cycle_ld4Lane_ec24_form
  ld4LanePost_encode_inj ld4Replicate_encode_inj ld4ReplicatePost_encode_inj
  ld1Mult_encode_inj ld1MultPost_encode_inj structureEntry_ld1Mult_form
  ld2Mult_encode_inj ld2MultPost_encode_inj structureEntry_ld2Mult_form
  ld3Mult_encode_inj ld3MultPost_encode_inj structureEntry_ld3Mult_form
  ld4Mult_encode_inj ld4MultPost_encode_inj structureEntry_ld4Mult_form
)
end

end IsaWitness.Release.Export.L6SimdStructL5AP4
