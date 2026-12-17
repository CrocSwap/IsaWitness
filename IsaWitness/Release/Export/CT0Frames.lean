/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleRegFrame
public import IsaWitness.Release.TwoRun.CycleFetchPF
public import IsaWitness.Release.TwoRun.FetchReadySame

/-!
# [X] `Release.Export.CT0Frames`: the cycle's register frames and the fetch label (D2122 T6)

* `CycleRegFrame`: `FpKeep fp s t` (registers outside `fp` copied, `EDSCR`'s `HDE`/`TDA`/`STATUS`
  kept, memory/tags/events equal) and the label facts it keeps, each under a `decide`-checked
  disjointness; `BookKeep = FpKeep bookFp` at the prefix, fetch address, fetch registers and
  `midState`; `fpKeep_endCore` at the cycle end; `FpKeep.epilogueReady`. Register-only: the fetch
  walk's AF update goes through D2169 (`SvcCycleAF`).
* `instructionExecute_spair_fetchedW_nuPF` (`CycleFetchPF`): `nuP` with the part before the decode
  at a fetch label `F` (`F.Le S`).
* `fetchReady_same_regs_mem` (`FetchReadySame`): `FetchReady` depends on registers and memory only.
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun (instructionExecute_spair_fetchedW_nuPF)
export IsaWitness.Release.TwoRun.FetchReadySame (fetchReady_same_regs_mem
  ifetchAcc_fetchInstrRegs_none)
export IsaWitness.Release.TwoRun.CycleRegFrame (debugOff_of_agree debugOffLocs Disj Disj.sub
  FpKeep BookKeep bookFp fetchInstrFp FpKeep.agree FpKeep.debugOff FpKeep.featureImpl
  FpKeep.featureAt FpKeep.pc FpKeep.see FpKeep.gpr FpKeep.pstate FpKeep.bttNotReset
  FpKeep.edesrZero FpKeep.emulatorOff FpKeep.cfgAt FpKeep.viewKeep FpKeep.brbeOffR FpKeep.census
  userCtxLocs FpKeep.userCtx quietPendLocs FpKeep.quietPend FpKeep.profInv implLocs
  FpKeep.implParams bookKeep_pipeReg bookKeep_fetchAddr fetchInstr_frames bookKeep_fetchInstr
  bookKeep_midState fpKeep_of_frames fpKeep_endCore epilogueLocs FpKeep.epilogueReady
  bookFp_cfgLocs endFp_cfgLocs BookKeep.censusB FpKeep.censusE)
