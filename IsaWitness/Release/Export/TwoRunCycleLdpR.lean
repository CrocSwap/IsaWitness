/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpR
public import IsaWitness.Release.TwoRun.PairReadScopeAF

/-!
# [X] `Release.Export.TwoRunCycleLdpR`: the satisfiable LDP cycle decode rule (CT0 O9b)

Exports `Release.TwoRun.CycleDecLdpR`, `Release.TwoRun.MemReadPProofY`,
`Release.TwoRun.SLdpP` and `Release.TwoRun.PairReadScopeAF`:
* `ldp_decodeExecute_spairR`: the LDP (signed offset) decode step from `⟨aluLab pub pubMem, I ∧ R⟩`
  to the `I` label minus `Rt`, `Rt2`, with the read pair at `I` as a premise, asked only for
  descriptors built from registers meeting `P` (`hP : ∀ s, I s → P s.regs`);
* `ldp_decodeExecute_spairY`: the same at `I := LoadTableInv r₀ pubMem ∧ Y`, read pair discharged,
  alignment (`PairReadScope`) and `ScopeRegs` asked at `LoadTableInv ∧ Y` states;
* `memReadP_spairAtE_dischargedY`, `PairReadScope`, `ScopeRegs`, `decodeExecute_spair_of_sruleE_R`;
* `SLdpP.sldpOffset_decode_pair_atP`: `Forms.TwoRun.sldpOffset_decode_pair_at` keeping a predicate
  on the descriptor's registers. The original asks its read premise for every `r : Regs`, and no
  read scope can name `InScope` for all of them;
* `PairReadScopeAF.pairReadScope_applyUpdate`: `PairReadScope` (one quantity or two halves)
  survives a read walk's access-flag update. This is the `hYup` for a `Y` that pins the data
  VA's scope; `AFStep` and `pairReadScope_of_afStep` are the step relation behind it.
These replace `ldp_decodeExecute_spair` at the CT0 LDP words (0, 1, 12, 15 of `lessThanBit`). That
rule's start invariant must give `UserReady` and survive the decode's `SEE` write, so it is empty.
O9b for CT0 needs the per-word instances (`CT0WLdp`); these rules alone do not discharge it.
-/

public section

export IsaWitness.Release.TwoRun (ldp_decodeExecute_spairR ldp_decodeExecute_spairY
  memReadP_spairAtE_dischargedY PairReadScope ScopeRegs decodeExecute_spair_of_sruleE_R)
export IsaWitness.Release.TwoRun.SLdpP (sldpOffset_decode_pair_atP sldpOffset_decode_pair_atP_ns)
export IsaWitness.Release.TwoRun.PairReadScopeAF (pairReadScope_applyUpdate pairReadScope_of_afStep
  AFStep afStep_self_leaf translate_read_update_spec)
