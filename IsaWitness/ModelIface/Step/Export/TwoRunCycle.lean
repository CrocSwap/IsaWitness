/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleDraws
public import IsaWitness.ModelIface.Step.TwoRun.CycleReset

/-!
# [X] `ModelIface.Step.Export.TwoRunCycle`: single-run cycle-prologue facts (D1678, D1687)

Re-exports `cycleReq` and `cycleDraws_run` (`cycleDraws s = .ok (cycleReq s.choiceState) s`) and
`resetCheck_run` (off reset, `resetCheck s = .ok () s`) for `Release.TwoRun.CyclePrologue` and the
sequential cycle lemma.
-/
