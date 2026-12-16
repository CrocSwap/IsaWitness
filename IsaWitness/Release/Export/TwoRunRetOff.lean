/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetOff

/-!
# `Release.Export.TwoRunRetOff`: RET's cycle decode step with no profiling premise (lane M3)

`ret_decodeExecute_spair_off`: RET's decode step at the label `⟨pub, pubMem, ProfOffInv⟩`
(`ProfOffInv` = `ProfInv` ∧ `ProfOffR`: SPE and BRBE off at EL0, as a register predicate), with
the premises of `ret_decodeExecute_spair` minus the OPEN `ProfilePair`, plus `speReads` and
`PMSIDR_EL1` public and nothing public in `CycleAmbient` (`cyclePubP` meets all of these,
`cyclePubP_joint`). `ProfOffInv` follows from `Debug.Off`, the BRBE register facts `BrbeOffR`
(EL0, no AArch32 EL0, EL3 implemented, `MDCR_EL3.SBRBE = 0`) and `ProfInv`
(`profOffInv_of_off`). The profiling calls are discharged by `branchProfilePair_profOff`.
-/

public section
namespace IsaWitness.Release.Export.TwoRunRetOff
export IsaWitness.Release.TwoRun (isBranchProf BranchProf BranchProfilePair QuietPB ProfOffInv
  profPubLocs cyclePubP retWritesP pair_quietPB quietPBForm_decode_pair retWritesP_ok
  agree_of_restoreAmb profOffInv_amb quiet_pairM branchProfilePair_profOff profOffInv_frames
  sret_decode_pair_off profOffInv_of_off profOff_le_aluLab aluLab_le_profOff
  ret_decodeExecute_spair_off cyclePubP_joint cyclePub_sub_P)
export IsaWitness.ModelIface.Step.TwoRun.ProfileOff (SpeOffR BrbeOffR ProfOffR brbeState
  speOffR_of_answers profOffR_of_off profOffR_agree speBranch_quietR brbeBranch_quietR
  speBranch_occ brbeBranch_run)
end IsaWitness.Release.Export.TwoRunRetOff
