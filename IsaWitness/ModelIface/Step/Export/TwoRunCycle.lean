/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleDraws
public import IsaWitness.ModelIface.Step.TwoRun.CycleReset
public import IsaWitness.ModelIface.Step.TwoRun.CyclePending
public import IsaWitness.ModelIface.Step.TwoRun.CycleFrame
public import IsaWitness.ModelIface.Step.TwoRun.CycleMid
public import IsaWitness.ModelIface.Step.TwoRun.CycleEnd
public import IsaWitness.ModelIface.Step.TwoRun.CycleEndOcc
public import IsaWitness.ModelIface.Step.TwoRun.CycleChoice
public import IsaWitness.ModelIface.Step.TwoRun.CycleDecode
public import IsaWitness.ModelIface.Step.TwoRun.CycleRetry

/-!
# [X] `ModelIface.Step.Export.TwoRunCycle`: single-run cycle-prologue facts (D1678, D1687)

Re-exports `cycleReq` and `cycleDraws_run` (`cycleDraws s = .ok (cycleReq s.choiceState) s`) and
`resetCheck_run` (off reset, `resetCheck s = .ok () s`) and `takePending_false_same` (an EL0
interrupt poll returning `false` keeps `Drive.Same`), and the instruction-frame facts
(`userPrefix_run`, `pipe_frames`, the `userMid` sequence form `userMid_run'`, the cycle end
`userEnd_run`), and the decode-step pairing (`decodeExecute_spair`, with the `SEE` retry
`decodeExecute_spair'`) for
`Release.TwoRun.CyclePrologue` and the
sequential cycle lemma.
-/
