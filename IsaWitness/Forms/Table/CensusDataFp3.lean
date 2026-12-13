/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.CensusDataDefs

/-! Slice 3 (forms 600..799) of the census footprint pairwise-disjoint/nodup check. -/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.CensusData
open IsaWitness.Std.Cycle

public theorem checkFp_slice3 :
    ((allForms.drop 600).take 200).all checkFp = true := by
  decide +kernel

end IsaWitness.Forms.Table.CensusData
