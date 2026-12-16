/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SBridge

/-!
# [X] `Release.Export.TwoRunSBridge`: state-invariant Grades bridge (D1678)

Re-exports `twoRunStepP_of_spair`, `ok_iff_of_spairAt`, `twoRunStepFullP_of_spair`, and
`sReadyPub_of_readyPub` for Release-level two-run rules carrying `State → Prop` invariants.
-/
