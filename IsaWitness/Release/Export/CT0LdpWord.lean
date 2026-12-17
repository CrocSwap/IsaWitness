/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.LdpWord
public import IsaWitness.Release.TwoRun.LdpReadOk

/-!
# [X] `Release.Export.CT0LdpWord`: one rule for a card's signed-offset `LDP` words (D2122 E2)

* `ldpWord_spair` over the single-state closure record `LdpStepInv` (`Release.TwoRun.LdpWord`),
  with `walk_of_inv` (walk-register agreement from the record) and `walkNonPubEq_of_base`.
* `ldp_hcall_of_view` (`Release.TwoRun.LdpReadOk`): the rule's `hcall` from a readable view at the
  post-prefix registers.
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun.LdpWord (LdpStepInv walk_of_inv walkNonPubEq_of_base
  ldpWord_spair)
export IsaWitness.Release.TwoRun.LdpReadOk (seeI ldpVA ldpAcc postSee ldp_hcall_of_view)
