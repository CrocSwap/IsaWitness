/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.LdpWordNs

/-!
# [X] `Release.Export.CT0LdpWordNs`: the card `LDP` word rule with `SPESampleSubclass` secret

* `ldpWord_spairNs` (`Release.TwoRun.LdpWordNs`): `CT0LdpWord.ldpWord_spair` with `hsys` over
  `sysReadsNs` (every system read but `SPESampleSubclass`, which a card's public set cannot hold),
  the SPE tail excluded by the record's `noSPE`.
* `ldp_decodeExecute_spairWXHNs`: the underlying rule.
* `sysReadsNs`, the public-set premise's list.
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun.LdpWordNs (ldpWord_spairNs ldp_decodeExecute_spairWXHNs)
export IsaWitness.Forms.TwoRun (sysReadsNs)
