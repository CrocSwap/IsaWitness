/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOff
public import IsaWitness.Release.TwoRun.RetOffLtb
public import IsaWitness.Release.TwoRun.CycleChoiceRetired
public import IsaWitness.Release.TwoRun.CycleTopNSR
public import IsaWitness.Release.TwoRun.CT0VNS
public import IsaWitness.Release.TwoRun.CycleInstrNoUndef
public import IsaWitness.Release.TwoRun.CT0VL
public import IsaWitness.Release.TwoRun.RetOffR
public import IsaWitness.Release.TwoRun.RetOffRWitness
public import IsaWitness.Release.TwoRun.RetWord
public import IsaWitness.Release.TwoRun.WalkCensus
public import IsaWitness.Release.TwoRun.DecodeNoErrAlu
public import IsaWitness.Release.TwoRun.DecodeNoErrRet
public import IsaWitness.Release.TwoRun.DecodeNoErrWitness
public import IsaWitness.Release.TwoRun.CoreFrameOff
public import IsaWitness.Release.TwoRun.DecodeNoErrRetWitness
public import IsaWitness.Release.TwoRun.CoreFrameWitness
public import IsaWitness.Release.TwoRun.FetchReadyFrame
public import IsaWitness.Release.TwoRun.CycleFetchS0
public import IsaWitness.Release.TwoRun.FetchReadyPreWitness
public import IsaWitness.Release.TwoRun.ReadyCfgFrame
public import IsaWitness.Release.TwoRun.RetDecodeRunWitness

/-!
# `Release.Export.TwoRunRetOff`: RET's cycle decode step with no profiling premise (lane M3)

`ret_decodeExecute_spair_off`: RET's decode step at the label `⟨pub, pubMem, ProfOffInv⟩`
(`ProfOffInv` = `ProfInv` ∧ `ProfOffR`: SPE and BRBE off at EL0, as a register predicate), with
the premises of `ret_decodeExecute_spair` minus the OPEN `ProfilePair`, plus `speReads` and
`PMSIDR_EL1` public and nothing public in `CycleAmbient` (`cyclePubP` meets all of these,
`cyclePubP_joint`). `ProfOffInv` follows from `Debug.Off`, the BRBE register facts `BrbeOffR`
(EL0, no AArch32 EL0, EL3 implemented, `MDCR_EL3.SBRBE = 0`) and `ProfInv`
(`profOffInv_of_off`). The profiling calls are discharged by `branchProfilePair_profOff`.

CT0 O10 (`RetOffLtb`): the same step at a scope label with invariant `True`
(`ret_decodeExecute_spair_offS`), the public-set conditions for GPR filters of `cyclePubP`
(`cyclePubP_filter`), and `BrbeOffR` kept by every card form's write set
(`brbeOffR_frames`, `card_writes_avoid_brbe`).

CT0 O6 (`CycleChoiceRetired`): `hpmuR` discharged by
`pmuInstRetired_quietChoicePair_discharged` (extra premise: `FEAT_PMUv3_ICNTR` not implemented).

CT0 O5 (`CycleTopNSR`): `topLevel_spair_nsR` asks the no-SError premise only after the draws and
the poll (`hnsR`), which `hnsR_of_cycleResult` discharges from the card's `SveV1.CycleResult`;
`ct0V_chain_R` / `ct0V_chain_CR` (`CT0VNS`): the indexed chain with it.

CT0 O7 (`CycleInstrNoUndef`): the instruction step without `hexc`, from a single-run premise
`hund` (no `UndefLike` error from the caught block), with launch-1's weak fetch.

CT0 O4a (`CT0VL`): `LockstepV` from the cycle pairing and the single-run rest of the cycle
(`lockstepV_of_top`); `ct0V_chain_RL`: the indexed chain with no lockstep premise.

RET vacuity fix (`RetOffR`): `ret_decodeExecute_spair_off` / `_offS` hold only for an empty
`sinv` (`UserReady` on `sinv` and `sinv` after the decode's SEE write); cite
`ret_decodeExecute_spair_offR` / `_offSR` (start `I ∧ R`, end `I`) instead; `retR_nonvacuous`:
the CT0 witness states meet their start hypotheses. CT0 O9b (`RetWord`): `retWord_hdec`, the
decode step at the card's `RET X30` word (`0xd65f03c0`) at the ALU label.

WalkBase census A (`WalkCensus`): `walk_next`, a user cycle keeps `walkLocs` (the walk baseline
but `EDSCR` and `walkGicSpe`), from the card's `Start` bundle and the word's split obligation.

Decode `hnoerr` (`DecodeNoErr`, `DecodeNoErrAlu`): a form's decode returns normally where a case's
program cannot fail (`NoFailProg`); per form for the card's ALU/shift words and `UBFM`; `RET`:
cite `ret_decode_ok_ready` (`DecodeNoErrRetK`: `StepReady`, `FEAT_GCS = false`; profiling via the
closed `S3ProfileOff` facts), witnessed by `retDecodeNoErr_nonvacuous`. DO NOT CITE
`ret_decode_ok`: its `hprof` (every profile call keeps all registers) is likely unsatisfiable when
the PMU counts (`SvebRetStep`). `LDP` is not covered (its `hnoerr` is a memory fact).
Non-vacuity: `decodeNoErr_nonvacuous` at `LtbCt0Witness.stK` (`ORN`, `UBFM` words; RET's GCS off
and `ProfOffInv`).

Core frame (`CoreFrame`, `CoreFrameOff`): a `SEE` write (any value), an `X[d]` write and a draw-
occurrence change keep `cfgAt`, the EL0 views (`el0ReadByte?`, `el0FetchPA?`, `NormalLeaf`,
`CodeAtPC`) and the register facts (`BttNotReset`, `EdesrZero`, `QuietPend`, `ProfInv`,
`featureAt`, `Debug.UserCtx`, `KernelMaintainedCfg`, `Debug.Off`). `FetchReadyFrame`: `FetchReady`
under the `SEE` and `X[d]` writes, and `Debug.Off` with no premise (`debugOff_seeSet'`,
`debugOff_writeX64'`, via `GprScope`: the fetch/debug queries never read the general registers).
Their premises are met at `stK` (`LtbCt0Ready.fetchReady_stK`, `LtbCt0Witness.off`).
`CycleFetchS0`: the fetched step from a start label `⟨S.lab, q₀⟩` (`FetchReady` before the fetch
only) to `S` (`instructionExecute_spair_fetchedW_nu₀`): infrastructure, D2049 OPEN (no joint
instance of its premises yet). `FetchReadyPre`: `FetchReady` kept by `pipeReg` / `fetchAddrSet`
(its `hsinvP₀` / `hsinvA₀` `FetchReady` halves; witness `fetchPre_nonvacuous` at `stK`).
`ReadyCfgFrame`: `ImplementationParametersWellFormed` /
`CensusReady` kept by `SEE.set` / `writeX64` (iff, no hypotheses). `RetDecodeRun`: every normal
return of `RET`'s decode (`ret_decode_run`: same memory; registers `retWrite a u.regs` with `u`
off `retRegs (SEE.set …)` only on `CycleAmbient`); witness `retDecodeRun_nonvacuous` at `stK`.
-/

public section
namespace IsaWitness.Release.Export.TwoRunRetOff
export IsaWitness.Release.TwoRun (isBranchProf BranchProf BranchProfilePair QuietPB ProfOffInv
  profPubLocs cyclePubP retWritesP pair_quietPB quietPBForm_decode_pair retWritesP_ok
  agree_of_restoreAmb profOffInv_amb quiet_pairM branchProfilePair_profOff profOffInv_frames
  sret_decode_pair_off profOffInv_of_off profOff_le_aluLab aluLab_le_profOff
  ret_decodeExecute_spair_off cyclePubP_joint cyclePub_sub_P
  ret_decodeExecute_spair_offS isGprLoc cyclePubP_filter brbeLocs brbeOffR_agreeB brbeOffR_frames
  addWritesB subWritesB andWritesB bicWritesB ornWritesB orrWritesB ubfmWritesB addWritesB_ok
  subWritesB_ok andWritesB_ok bicWritesB_ok ornWritesB_ok orrWritesB_ok ubfmWritesB_ok
  card_writes_avoid_brbe pmuInstRetired_quietChoicePair_discharged innerNS_of_reach
  hnsR_of_cycleResult topLevel_spair_nsR ct0V_chain_R ct0V_chain_CR
  execHandler_spair_nu instructionExecute_spairAt_nu instructionExecute_spair_fetchAt_nu
  instructionExecute_spair_fetchedW_nu lockstepV_of_top ct0V_chain_RL
  decodeExecute_spair_of_sruleReady ret_decodeExecute_spair_offR ret_decodeExecute_spair_offSR
  retR_nonvacuous retX retX_encode retWord_hdec walk64 pinFields walkLocs walkGicSpe
  walkLocs_reach walkLocs_end walkLocs_see walk_profile walk_memRead walk_next
  NoFailProg NoFailProg.run_ok decode_ok_of_step decode_noerr_of_step btiStep_decode_ok
  guardedBtiStep_decode_ok btiFault_of_btype addShift_decode_ok subShift_decode_ok
  andShift_decode_ok bicShift_decode_ok ornShift_decode_ok orrShift_decode_ok ubfm_decode_ok
  btiStep_decode_ok_at ret_decode_ok ornX ubfmX ornX_encode ubfmX_encode decodeNoErr_nonvacuous
  el0ReadByte?_congr el0FetchPA?_congr normalLeaf_congr codeAtPC_congr cfgAt_seeSet cfgAt_writeX64'
  cfgAt_sameRegs writeX64_eq featureAt_seeSet featureAt_writeX64 bttNotReset_seeSet
  bttNotReset_writeX64 edesrZero_seeSet edesrZero_writeX64 quietPend_seeSet quietPend_writeX64
  profInv_seeSet profInv_writeX64 userCtx_seeSet userCtx_writeX64 atom_holds_seeSet
  atom_holds_gprSet kmcAtoms_noSee kmc_seeSet kmc_gprSet debugOff_transport debugOff_seeSet
  debugOff_writeX64 ret_decode_ok_ready retDecodeNoErr_nonvacuous coreFrame_nonvacuous gprOf
  writeX64_gprOf writeX64_W debugOff_seeSet' debugOff_writeX64' fetchReady_seeSet
  fetchReady_writeX64 sFetchPairAt_walkPair₀ sFetchPairAt_weak₀
  instructionExecute_spair_fetchedW_nu₀ implParams_seeSet census_seeSet implParams_writeX64
  census_writeX64 btiStep_decode_run_at ret_decode_run retDecodeRun_nonvacuous)
export IsaWitness.Release.TwoRun.GprScope (gprAll ifetchAcc_gpr inScope_gpr debugOff_gpr)
export IsaWitness.Release.TwoRun.FetchPre (fetchReady_pipeReg fetchReady_fetchAddrSet
  fetchPre_nonvacuous)
export IsaWitness.ModelIface.Step.TwoRun.ProfileOff (SpeOffR BrbeOffR ProfOffR brbeState
  speOffR_of_answers profOffR_of_off profOffR_agree speBranch_quietR brbeBranch_quietR
  speBranch_occ brbeBranch_run)
end IsaWitness.Release.Export.TwoRunRetOff
