/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.CensusDataDefs

/-! Slice 1 (forms 200..399) of the census footprint pairwise-disjoint/nodup check. -/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.CensusData
open IsaWitness.Std.Cycle

public theorem checkFp_slice1 :
    ((allForms.drop 200).take 200).all checkFp = true := by
  decide +kernel

end IsaWitness.Forms.Table.CensusData
