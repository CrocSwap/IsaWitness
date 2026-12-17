/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.LdpWordNs
public import IsaWitness.Release.TwoRun.LdpReadFacts
public import IsaWitness.Release.TwoRun.ViewKeepRead
public import IsaWitness.Release.TwoRun.LdpReadFactsWitness

/-!
# [X] `Release.Export.CT0LdpWordNs`: the card `LDP` word rule with `SPESampleSubclass` secret

* `ldpWord_spairNs` (`Release.TwoRun.LdpWordNs`): `CT0LdpWord.ldpWord_spair` with `hsys` over
  `sysReadsNs` (every system read but `SPESampleSubclass`, which a card's public set cannot hold),
  the SPE tail excluded by the record's `noSPE`.
* `ldp_decodeExecute_spairWXHNs`: the underlying rule.
* `sysReadsNs`, the public-set premise's list.
* `LdpReadFacts` (`Release.TwoRun.LdpReadFacts`): the per-state facts of the paired read at the
  word's start state, their frames (same registers and memory, `choiceOcc`, `SEE`, `X[d]` with
  `d ≠ Rn`, a read walk's leaf update) and the rule's `hcall` from them.
* `readPAs_keep` (`Release.TwoRun.ViewKeepRead`): facts about every successful EL0 read PA move
  along `ViewKeep` (e.g. a card's limb PAs in its secret set, across a leaf update).
* `ldpReadFacts_stK`, `ldpReadFacts_nonvacuous`, `readPAs_keep_nonvacuous`
  (`Release.TwoRun.LdpReadFactsWitness`): D2049 witnesses at `LtbCt0Witness.stK k`.
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun.LdpWordNs (ldpWord_spairNs ldp_decodeExecute_spairWXHNs)
export IsaWitness.Forms.TwoRun (sysReadsNs)
export IsaWitness.Release.TwoRun.LdpReadFacts (LdpReadFacts ldpReadFacts_regs_mem ldpReadFacts_occ
  ldpReadFacts_seeSet ldpVA_writeX64 ldpReadFacts_writeX64 ldpReadFacts_leafUpdate
  ldpReadFacts_hcall bigEndPre_of_userCtx)
export IsaWitness.Release.TwoRun.ViewKeepRead (rdAcc readOk_back readPAs_keep)
export IsaWitness.Release.TwoRun.LdpReadFactsWitness (ldpReadFacts_stK ldpReadFacts_nonvacuous
  readPAs_keep_nonvacuous)
