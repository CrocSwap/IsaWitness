/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SecKeep
public import IsaWitness.Release.TwoRun.SecKeepWitness

/-!
# [X] `Release.Export.TwoRunSecKeep`: generic PA, `FetchReady`, and `WalkRegsEqHDE` exports

Public export of `okResult_pa_eq_of_taken2`, `el0ReadPA_eq_of_taken2`, `el0FetchPA_eq_of_taken2`,
`normalLeaf_of_taken2`, `el0ReadByte?_of_seeReset`, `fetchReady_of_s3Hyp_taken2`, `walkNonPub64`,
`walkNonPubPS`, `WalkNonPubEq`, `walkRegsEqHDE_of_agree_debugOff`, and their D2049 concrete
non-vacuity witnesses (`secKeep_la_nonvacuous`, `fetchReady_of_s3Hyp_taken2_nonvacuous`,
`walkRegsEqHDE_of_agree_debugOff_nonvacuous`) for D2122 `L-a`, `L-b`, `L-c`.
-/
