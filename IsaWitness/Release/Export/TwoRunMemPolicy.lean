/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.MemPolicy

/-!
# `Release.Export.TwoRunMemPolicy`: the policy class of the load rules' `MemReadPair` (D1634)

Exports `Release.TwoRun.MemPolicy`: `memReadLocs`, `TablesPublic`, and the proved facts that for
a policy in the class (`translationControlLocs` public, `TablesPublic` at the pre-state) every EL0
translation is the same in both runs (`translation_low'`, C2 discharged) and the class transfers
across low pairs (`tablesPublic_low`). `MemReadPair` itself stays OPEN.

Claim condition `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`): UNKNOWN values are chosen
independently of secret data (both runs draw from the same public choice state).
-/

public section
namespace IsaWitness.Release.Export.TwoRunMemPolicy
export IsaWitness.Release.TwoRun (memReadLocs TablesPublic memOf_low tableBytesAgree_of_low
  translation_low translation_low' tablesPublic_low)
end IsaWitness.Release.Export.TwoRunMemPolicy
