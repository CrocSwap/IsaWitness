/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.PairAlignedHalves

/-!
# [X] `Release.Export.TwoRunPairHalves`: the LDP read domain from in-quantity reads

Exports `Release.TwoRun.PairAlignedHalves`: `pairAligned_of_aligned` builds
`PairAlignedInScopeAtP va 16 tag s` (the LDP X-pair read domain of `ldp_decodeExecute_spairW` /
`LdpScope`) from `AlignedInScopeAtP` of the in-quantity reads at `s` (the 16-byte read, or the two
8-byte halves); `second_half` is the step past the first half's access-flag update. For sourcing
`LdpScope` at the CT0 LDP words from a per-byte view (ledger L5, `docs/ct/CT0-O9B-LDP-OPEN.md`).
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun.PairAlignedHalves (pairAligned_of_aligned second_half)
