# CT0 O9b LDP words: status after the ledger (btypenext)

Status of `CT0-O9B-LDP-OPEN.md`. That file is add-only, so updates go here.

| ID | Status | Where |
|---|---|---|
| L4 | **PASS** (reviewer-2, 2026-12-17) | `Release/Export/LtbCt0LdpScope.lean`: `ldpScope_stK`, `ldpScope_stK_ct0` (IsaWitness main `0ada11f22`) |
| L5 | OPEN. Sourcing kit landed: `pairAligned_of_aligned` builds `PairAlignedInScopeAtP va 16` from single in-quantity `AlignedInScopeAtP` reads | `Release/Export/TwoRunPairHalves.lean` |

`ldpScope_stK`: "no access-flag update" at `stK` holds because the four reads' leaf descriptors
already have AF = 1, so the read walk's update is `none` (`LtbWitness.chkC`). It does **not** hold
because hardware AF update is off: `stK` has `TCR_EL2.HA = 1` (checked by reviewer-2). States
where AF is clear are covered by the frames (`ldpScope_applyUpdate`, `second_half`), not by this
witness.
