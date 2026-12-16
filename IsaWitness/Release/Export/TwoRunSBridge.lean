/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SBridge

/-!
# [X] `Release.Export.TwoRunSBridge`: state-invariant Grades bridge (D1678)

Re-exports `twoRunStepFullP_of_spair_cardInv` (the ClaimCard `cardInv → S.lab.inv ∧ S.sinv` lift
that closes Reviewer-2 MED-1 and should be cited by release claims), `twoRunStepP_of_spair`,
`twoRunStepFullP_of_spair`, `ok_iff_of_spairAt`, `sReadyPub_of_readyPub`, `slow_refl`, and
`slow_nonvacuous`.
-/
