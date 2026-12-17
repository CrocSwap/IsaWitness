/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.LdpHcallReady

/-!
# [X] `Release.Export.CT0LdpHcall`: the `LDP` rule's `hcall` from the word's own state (D2122 E3)

`ldp_hcall_of_ready` (`Release.TwoRun.LdpHcallReady`): `ldpWord_spair`'s `hcall` from fetch
readiness, data-memory backing, load readiness, the access registers, read/descriptor separation
and 16 EL0-readable bytes on normal leaves at the `LDP` word's start state; with
`dataMemoryBacked_seeSet`.
Not a CT0 claim.
-/

public section
export IsaWitness.Release.TwoRun.LdpHcallReady (dataMemoryBacked_seeSet ldp_hcall_of_ready)
