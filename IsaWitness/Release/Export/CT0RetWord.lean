/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetWordDefs
public import IsaWitness.Release.TwoRun.RetWordInv
public import IsaWitness.Release.TwoRun.RetFrameKeep
public import IsaWitness.Release.TwoRun.RetWordWitness

/-!
# [X] `Release.Export.CT0RetWord`: RET word pairing from a closure record (D2122 E-ret)

* E-ret (`Release.TwoRun.RetWordInv`): `retWord_spair`, the decode pairing of `RET Xn` at the ALU
  label from the closure record `RetStepInv I` (`RetWordDefs`: `I` kept along `RetFrame`, the
  readiness facts) and `SEE = -1` at the start; public set unchanged.
* E-frame for `RetFrame` (`Release.TwoRun.RetFrameKeep`): `retFrame_agree` (agreement off
  `retFp`), `featureAt`, `ProfInv`, `ProfOffInv`, implementation parameters, census, `QuietPend`,
  `cfgAt`, `ViewKeep`, `BrbeOffR`, `PSTATE` and the bank entries off `retFp` kept, the
  `StepReady` facts of the end state; `retBase_stepInv`, `RetStepInv.and`, `RetStepInv.of_parts`.
* D2049 (`Release.TwoRun.RetWordWitness`): `retBase_stK`, `retWord_nonvacuous` (word 34,
  `RET X30`, at `stK`).
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun.RetWord (retFp RetFrame RetStepInv RetStepInv.userReady
  retWord_spair retFrame_agree retFrame_featureAt retFrame_implParams retFrame_census
  retFrame_profInv retFrame_profOffInv retFrame_quietPend retFrame_cfgAt retFrame_viewKeep
  RetFrame.stepReady RetFrame.mem RetFrame.off RetFrame.user RetFrame.btt RetFrame.edesrZero
  RetFrame.emulatorOff RetBase retBase_stepInv RetStepInv.and RetStepInv.of_parts retFrame_brbeOffR
  retFrame_pstate retFrame_bank64 retFrame_bank32 retFrame_bank128 retFrame_bankVB32
  retFrame_bankIntId retFrame_bankSignal retFrame_bankBool)
export IsaWitness.Release.TwoRun.RetWordWitness (retBase_stK retWord_nonvacuous)
