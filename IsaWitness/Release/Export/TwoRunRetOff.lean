/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOff
public import IsaWitness.Release.TwoRun.RetOffLtb
public import IsaWitness.Release.TwoRun.CycleChoiceRetired
public import IsaWitness.Release.TwoRun.CycleTopNSR
public import IsaWitness.Release.TwoRun.CT0VNS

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
  hnsR_of_cycleResult topLevel_spair_nsR ct0V_chain_R ct0V_chain_CR)
export IsaWitness.ModelIface.Step.TwoRun.ProfileOff (SpeOffR BrbeOffR ProfOffR brbeState
  speOffR_of_answers profOffR_of_off profOffR_agree speBranch_quietR brbeBranch_quietR
  speBranch_occ brbeBranch_run)
end IsaWitness.Release.Export.TwoRunRetOff
