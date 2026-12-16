/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpR

/-!
# [X] `Release.Export.TwoRunCycleLdpR`: the satisfiable LDP cycle decode rule (CT0 O9b)

Exports `Release.TwoRun.CycleDecLdpR` and `Release.TwoRun.MemReadPProofY`:
* `ldp_decodeExecute_spairR`: the LDP (signed offset) decode step from `⟨aluLab pub pubMem, I ∧ R⟩`
  to the `I` label minus `Rt`, `Rt2`, with the read pair at `I` as a premise;
* `ldp_decodeExecute_spairY`: the same at `I := LoadTableInv r₀ pubMem ∧ Y`, read pair discharged,
  alignment (`PairReadScope`) asked at `LoadTableInv ∧ Y` states;
* `memReadP_spairAtE_dischargedY`, `PairReadScope`, `decodeExecute_spair_of_sruleE_R`;
* `translate_read_update_none`, `HaOff`, `hYup_of_haOff`: with HA off a read walk writes no leaf,
  so `hYup` follows from `hYeq`.
These replace `ldp_decodeExecute_spair` at the CT0 LDP words (0, 1, 12, 15 of `lessThanBit`). That
rule's start invariant must give `UserReady` and survive the decode's `SEE` write, so it is empty.
-/

public section

export IsaWitness.Release.TwoRun (ldp_decodeExecute_spairR ldp_decodeExecute_spairY
  memReadP_spairAtE_dischargedY PairReadScope decodeExecute_spair_of_sruleE_R
  translate_read_update_none HaOff hYup_of_haOff)
