/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPPairWH

/-!
# [X] `ModelIface.Step.Export.TwoRunMemReadPWH`: the LDP `Mem_read__1` pair on `WalkRegsEqHDE`

Re-exports `MemReadPPairWH.memReadP_qty_pair_bothWH` and `memReadP_cross_pair_bothWH` (the
`TwoRunMemReadPW` pairs with `WalkCongr.WalkRegsEqHDE` in place of `WalkRegsEq`, plus the second
run's release controls), and `regime0Sites_eq_of_walkRegsEqHDE`, for `Release.TwoRun` to
discharge `LdpOffset` at labels whose related pairs agree on walk registers only up to `_EDSCR`
outside `HDE` and the halted status (CT0's `ltbS`, `o13b_ltbS`).
Not a CT0 claim; D2049 witness owed (`o9b_spairY_nonvacuous` at `stK`).
-/
