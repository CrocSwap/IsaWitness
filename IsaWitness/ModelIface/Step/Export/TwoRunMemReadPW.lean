/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPPairW

/-!
# [X] `ModelIface.Step.Export.TwoRunMemReadPW`: the LDP `Mem_read__1` pair on `WalkRegsEq`

Re-exports `MemReadPPairW.memReadP_qty_pair_bothW` and `memReadP_cross_pair_bothW` (the
`TwoRunMemReadP` pairs with `WalkCongr.WalkRegsEq` in place of `UserContentRegsEq`), and
`regime0Sites_eq_of_walkRegsEq`, for `Release.TwoRun` to discharge `LdpOffset` at labels without
`_EDSCR` in their public list.
The non-vacuity obligation remains OPEN pending review of a concrete joint witness (D2049).
-/
