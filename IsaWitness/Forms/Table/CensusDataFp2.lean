/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.CensusDataDefs

/-! Slice 2 (forms 400..599) of the census footprint pairwise-disjoint/nodup check. -/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.CensusData
open IsaWitness.Std.Cycle

public theorem checkFp_slice2 :
    ((allForms.drop 400).take 200).all checkFp = true := by
  decide +kernel

end IsaWitness.Forms.Table.CensusData
