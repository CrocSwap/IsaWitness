/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpX

/-!
# [X] `Release.Export.TwoRunCycleLdpX`: the LDP decode rules for a non-SP base, no `hexc`/`hundef`

Exports `Release.TwoRun.CycleDecLdpX` and `MemReadDecodePX`:
* `ldp_decodeExecute_spairWX` / `ldp_decodeExecute_spairRX`: the LDP (signed offset) cycle decode
  step, as `ldp_decodeExecute_spairW` / `spairR` but with `hRn31 : x.Rn.toNat ≠ 31` in place of
  `hexc` (the SP-alignment fault pairing) and `hundef` (every draw);
* `DecodePX.sldpOffset_decode_pair_at_ns_PX`, `spairE_pairLoadProg_at_ns_PX`: the decode pairing;
* `DecodePX.spair_draw` with `draw_bits`, `draw_range02`, `draw_accDesc`: the three draws the LDP
  program makes pair at every label (choice-state reads, state unchanged).
`hexc` is unsatisfiable at labels whose invariant pins EL0: the fault's exception entry leaves EL0
before it throws, and the error case of `SResRel` asks the start label at the error state. So the
rules carrying it are vacuous there (D2049, reviewer-2 HIGH; `docs/ct/CT0-O9B-LDP-HEXC.md`). These
replace `spairW` for the CT0 LDP words (`Rn ∈ {0, 1}`). Not a CT0 claim; the D2049 witness is owed
with the CT0 instances.
-/

public section
export IsaWitness.Release.TwoRun (ldp_decodeExecute_spairWX ldp_decodeExecute_spairRX)
export IsaWitness.Release.TwoRun.DecodePX (sldpOffset_decode_pair_at_ns_PX
  spairE_pairLoadProg_at_ns_PX spair_draw draw_bits draw_range02 draw_accDesc)
