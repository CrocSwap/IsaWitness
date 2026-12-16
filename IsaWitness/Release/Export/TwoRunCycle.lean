/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CyclePrologue
public import IsaWitness.Release.TwoRun.CycleFrame
public import IsaWitness.Release.TwoRun.CycleMid
public import IsaWitness.Release.TwoRun.CyclePub
public import IsaWitness.Release.TwoRun.CycleChoice
public import IsaWitness.Release.TwoRun.CycleBaseline
public import IsaWitness.Release.TwoRun.CycleEnd
public import IsaWitness.Release.TwoRun.CycleEndOcc
public import IsaWitness.Release.TwoRun.CyclePubEnd
public import IsaWitness.Release.TwoRun.CycleFetch
public import IsaWitness.Release.TwoRun.CycleForm
public import IsaWitness.Release.TwoRun.CycleRetired
public import IsaWitness.Release.TwoRun.CycleHandler
public import IsaWitness.Release.TwoRun.CycleBody
public import IsaWitness.Release.TwoRun.CycleInstr
public import IsaWitness.Release.TwoRun.CycleFetchAt
public import IsaWitness.Release.TwoRun.CycleFetchWitness
public import IsaWitness.Release.TwoRun.CycleInstrFetched
public import IsaWitness.Release.TwoRun.CycleDecAddSubImm
public import IsaWitness.Release.TwoRun.CycleDecAluShift
public import IsaWitness.Release.TwoRun.CycleDecRet
public import IsaWitness.Release.TwoRun.CycleDecLdp
public import IsaWitness.Release.TwoRun.CycleInstrStep
public import IsaWitness.Release.TwoRun.CyclePubOK
public import IsaWitness.Release.TwoRun.NoPerfPmu
public import IsaWitness.Release.TwoRun.RunPair
public import IsaWitness.Release.TwoRun.CycleTop
public import IsaWitness.Release.TwoRun.CycleTopNS
public import IsaWitness.Release.TwoRun.CT0
public import IsaWitness.Release.TwoRun.CT0V
public import IsaWitness.Release.TwoRun.CT0VR
public import IsaWitness.Release.TwoRun.StepUpgrade
public import IsaWitness.Release.TwoRun.CycleDecAluShiftR

/-!
# [X] `Release.Export.TwoRunCycle`: the C6 cycle lift's prologue pairing (D1678)

Piece 1 of the C6 cycle lift. Landed so far: `cycleDraws_spair` (the cycle's request draws pair
from every `SLow S` pair, with equal requests and no events; claim condition `CC-TR-UNKNOWN`,
`Std.TwoRun.OraclePublic`) and `resetCheck_spair` (off reset, from `BttNotReset` in the state
invariant) and `takePending_spair_instr` (the interrupt poll on `.instr` cycles, both polls
`false`; Doug D1698; `TpiChoicePair` discharged by `tpiChoicePair_discharged`). Single-run forms:
`ModelIface.Step.Export.TwoRunCycle.cycleDraws_run`, `resetCheck_run`, `takePending_false_same`.
Piece 2a (the instruction frame, `Release.TwoRun.CycleFrame`), so far: `userPrefix_spair`,
`userFetchAddr_spair`, `reachFetch_spair` (S3's `ReachFetch` in both runs), `userMid_spair` (via
`quiet_spair`; `QuietChoicePair` for PMU/SPE discharged by `pmuInstSpec_quietChoicePair_discharged`
and `spePre_quietChoicePair_discharged`), and the cycle end `userEnd_spair` (single run
`userEnd_run`: `userEndCore` is `endCoreFn`, footprint `endFp` = `UserEndFrame.userEndFp`;
`QuietChoicePair` for `userEnd` discharged by `userEnd_quietChoicePair_discharged`, giving
`userEnd_spair_discharged`; `SSAdvance` reads `ssReads`, no `NZCV`; public set `cyclePubE`,
`cyclePubE_joint`). Fetch (b1, so far): `fetchWord_pair`, the fetched word is equal in both
runs under `LoadTableInv` when the code bytes are public memory (`CodePublicAt`).
Decode (b2): `decodeBody_spair_of_form` (the per-form decoder rules at a public `_PC`).
`SEE` retry `decodeExecute_spair'`; retired-instruction PMU step `retired_spair`.
Handler: `execHandler_spair` (OPEN `hexc`: `AArch64_UndefinedFault` pairs).
Body (b3.1): `instructionExecute_spair` from the step pairings (OPEN `SFetchPair`).
At one label (b3.2): `instructionExecute_spair_at`, `instructionExecute_spair_pubE`.
Narrowed fetch premise `SFetchPairAt` (own `_PC`): `instructionExecute_spair_fetchAt`.
`SFetchPairAt` is satisfiable: `sFetchPairAt_w11` (both runs at `W11.st`). With launch-1's
discharge: `instructionExecute_spair_fetched` (fetch discharged under `FetchReady`, `huregs`).
Decode step (`hdec`) per form: `decodeExecute_spair_of_rule`; ADD/ADDS/SUB/SUBS (immediate).
From state-invariant rules (`decodeExecute_spair_of_srule`): the seven register ALU/shift forms;
RET at `ProfInv` (OPEN `ProfilePair`) or at `GcsInv` (no profiling premise); LDP (signed offset,
memory read discharged, fault branch excluded by a single-run no-error premise). The
label-changing step `instructionExecute_spair_step` (decode from `S` to `S'`) and its fetched form;
its per-location premises bundled as `CyclePubOK`, kept by dropping written registers.
NoPerfEL0 (D-NOPERF): the PMU `QuietChoicePair` premises discharged under `PmuOff`.
Run join (B2): `runG_pair`, per-step `StepPair`s over indexed labels pair `RunG` runs.
Whole cycle (B1): `topLevel_spair` (OPEN `hserr`: SError entry), `stepPair_userCycle`.
Whole cycle (B4): `topLevel_spair_ns` (`hserr` replaced by no SError on the caught block, `hns`);
  `hpoll_of_quiet` (`hpoll` puts `UserCtx`, no FEAT_NMI and `QuietPend` into `S.sinv`).
CT0 statement (`CT0Claim`) and chain (`ct0_chain`, `ct0_chain_fetched`): every open piece
  (B4-LOCK `Lockstep`, SEE reset, no SError, B3/M3 decode rules) a named hypothesis.
Indexed CT0 (review-ct HIGH-2, MED-1): `CT0ClaimV` (one label per step, fixed length `N`),
  `LockstepV`, `ct0V_of_stepPairs`, `ct0V_chain`.
Carried pair relation (HIGH-B option B): `StepPairR`, `CT0ClaimVR`, `LockstepVR`, `PairKeeps`,
  `stepPairR_of`, `ct0VR_of_stepPairs`.
Scope upgrade (O9a): `SLow.upgrade`, `StepPair.upgrade`, `StepPair.weaken`.
Satisfiable ALU decode rules (A1 fix; `CycleDecAluShift`'s need an empty `sinv`):
  `decodeExecute_spair_of_srule_R`, `SPairAt.reErr`, `*Shift_decodeExecute_spairR`.
Nothing here is a CT0 claim for the cycle.
Joint public set: `cyclePub` meets the cycle frame's public-side conditions and the load (`_ns`,
`Forms.TwoRun.SysNs`: `SPESampleSubclass` may stay secret under `SpeIdle`) and ALU rules' at once
(`cyclePub_joint`; `subclass_not_cyclePub`).

Claim conditions: `CC-TR-UNKNOWN` (`Std.TwoRun.OraclePublic`: UNKNOWN values are chosen
independently of the secret) and `CC-TR-IRQPUBLIC` (Doug D1698: the interrupt schedule, i.e. at
which program step an interrupt is taken, is the same in both runs, chosen by the environment
independently of the secret; interrupt-taking cycles are kernel events, and the kernel handler is
outside the claim, the OS contract preserving the program view).
Cycle CT claim conditions from the fetch (boss 2026-12-16, for Doug as CT claim scope items):
* `CC-TR-SYSREGEQ` (named OPEN, `huregs` of `instructionExecute_spair_fetched`): both runs'
  registers are equal outside EL0 user content (`UserContentRegsEq`). Needed because the fetch's
  walk and access checks (`CreateAccDescIFetch`, `AArch64_TranslateAddress` via `Leak.Walk`'s
  `WalkLeakDetermined`) are proved equal only under it; agreement on the fetch's actual read set
  would suffice in principle but is not proved.
* `CC-TR-CODEPUB` (`CodePublicAt`, `FetchReady.inScope`): the fetched code bytes and the
  translation tables are public memory (the program text is public).
-/

public section
namespace IsaWitness.Release.Export.TwoRunCycle
export IsaWitness.Release.TwoRun (cycleDraws_spair resetCheck_spair TpiChoicePair
  takePending_spair_instr userPrefix_spair userFetchAddr_spair reachFetch_spair
  QuietChoicePair quiet_spair userMid_spair cyclePub cyclePub_edscr cyclePub_fetch cyclePub_amb
  cyclePub_cond cyclePub_mid cyclePub_vlow subclass_not_cyclePub cyclePub_joint
  agree_of_sub_pub tpiChoicePair_discharged pmuInstSpec_quietChoicePair_discharged
  spePre_quietChoicePair_discharged EdscrFixed pipeReg_preserves_edscr_low
  pipeReg_preserves_hde pipeReg_preserves_tda pipeReg_preserves_status
  pipeReg_id_of_edscr_fixed loadTableInv_pipeReg cycleFrameWrites CycleSysBaseline
  cycleSysBaseline_refl cycleSysBaseline_pipeReg cycleSysBaseline_fetchAddr
  cycleSysBaseline_midRest cycleSysBaseline_condSet cycleSysBaseline_see
  cycleSysBaseline_writeX64 userEnd_spair userEnd_quietChoicePair_discharged
  userEnd_spair_discharged cyclePubE cyclePub_sub_E cyclePubE_joint CodePublicAt
  el0FetchByte_pair fetchWord_pair decodeBody_run decodeBody_spair decodeBody_spair_of_form
  retired_spair execHandler_spair SFetchPair body_spair instructionExecute_spair
  instructionExecute_spair_at instructionExecute_spair_pubE cyclePubE_pc
  SFetchPairAt fetchAt_spair instructionExecute_spairAt instructionExecute_spair_fetchAt
  w11Reg w11Lab w11End w11_fetch_events w11Lab_nonempty sFetchPairAt_w11
  instructionExecute_spair_fetched
  decodeExecute_spair_of_rule add_decodeExecute_spair adds_decodeExecute_spair
  sub_decodeExecute_spair subs_decodeExecute_spair
  decodeExecute_spair_of_srule addShift_decodeExecute_spair subShift_decodeExecute_spair
  andShift_decodeExecute_spair bicShift_decodeExecute_spair ornShift_decodeExecute_spair
  orrShift_decodeExecute_spair ubfmShift_decodeExecute_spair
  SLab.le_invSwap prof_le_aluLab aluLab_le_prof gcs_le_aluLab aluLab_le_gcs
  ret_decodeExecute_spair retG_decodeExecute_spair
  SPairAtE.toSPairAt_noerr SPairAt.strengthen_ok ldp_decodeExecute_spair
  gradeEraseValue_eq instructionExecute_spair_step instructionExecute_spair_stepFetched
  CyclePubOK cyclePubOK_cyclePubE CyclePubOK.drop_xFp CyclePubOK.slab_drop
  PmuOff pmuEvent_pmuOff quietChoicePair_of_id pmuEvent_quietChoicePair
  StepPair stepPair_of_spairM StepPair.mono runG_pair_from runG_pair runG_pair_const
  userBody_eq SPairAt.bind_ok topHandler_spair topLevel_spair stepPair_instrCycle
  stepPair_userCycle SPairAt.tryCatch_ns topHandler_spair_ns topLevel_spair_ns hpoll_of_quiet
  CT0Claim Lockstep ct0_of_stepPair ct0_chain ct0_chain_fetched
  CT0ClaimV LockstepV ct0V_from ct0V_of_stepPairs ct0V_chain
  StepPairR StepKeeps PairKeeps stepPairR_of CT0ClaimVR LockstepVR ct0VR_from ct0VR_of_stepPairs
  SLow.upgrade StepPair.upgrade StepPair.weaken
  SPairAt.reErr decodeExecute_spair_of_srule_R addShift_decodeExecute_spairR
  subShift_decodeExecute_spairR andShift_decodeExecute_spairR bicShift_decodeExecute_spairR
  ornShift_decodeExecute_spairR orrShift_decodeExecute_spairR ubfmShift_decodeExecute_spairR)
export IsaWitness.ModelIface.Step.TwoRun (cycleReq cycleDraws_run resetCheck_run
  takePending_false_same prefixDrawn userPrefix_run pipe_frames
  fetchAddrSet fetchAddrFp userFetchAddr_run' fetchAddr_frames fetchAddr_agree
  condVal defaultCond_run emulator_run userMid_run userMid_run' midRest midRestFp midRest_frames
  midRest_agree condSet condFp cond_frames midState midCond midState_events recordInstr_eq
  pollLocs midLocs choiceAgree_of_query_requires takePending_false_choice_agree
  pmuInstSpec_choice_agree spePre_choice_agree itAdv endCoreFn userEndCore_run' endFp endFp_eq
  endCore_frames endReads endCore_agree nonOcc userEnd_run query_ssAdvance userEnd_occ
  userEnd_choice_agree ssReads ssAdvance_requires)
end IsaWitness.Release.Export.TwoRunCycle
