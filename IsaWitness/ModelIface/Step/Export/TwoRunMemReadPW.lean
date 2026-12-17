/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPPairW

/-!
# [X] `ModelIface.Step.Export.TwoRunMemReadPW`: the LDP `Mem_read__1` pair on `WalkRegsEq`

Re-exports `MemReadPPairW.memReadP_qty_pair_bothW` and `memReadP_cross_pair_bothW` (the
`TwoRunMemReadP` pairs with `WalkCongr.WalkRegsEq` in place of `UserContentRegsEq`), and
`regime0Sites_eq_of_walkRegsEq`, for `Release.TwoRun` to discharge `LdpOffset` at labels without
`_EDSCR` in their public list (the CT0 chain).
Not a CT0 claim; D2049 witness owed (`o9b_spairY_nonvacuous` at `stK`, after repin): the
rules here are OPEN in `docs/ct/CT0-O9B-LDP-OPEN.md` until that witness is reviewed.
-/
