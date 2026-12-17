/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpR
public import IsaWitness.Release.TwoRun.PairReadScopeAF
public import IsaWitness.Release.TwoRun.CycleDecLdpW
public import IsaWitness.Release.TwoRun.LdpScope

/-!
# [X] `Release.Export.TwoRunCycleLdpR`: the satisfiable LDP cycle decode rule (CT0 O9b)

Exports `Release.TwoRun.CycleDecLdpR`, `CycleDecLdpW`, `MemReadPProofY`, `MemReadPProofW`,
`LdpScope` and `PairReadScopeAF`:
* `ldp_decodeExecute_spairR`: the LDP (signed offset) decode step from `⟨aluLab pub pubMem, I ∧ R⟩`
  to the `I` label minus `Rt`, `Rt2`, with the read pair at `I` as a premise, asked only for
  descriptors built from registers meeting `P` (`hP : ∀ s, I s → P s.regs`; launch-1's
  `sldpOffset_decode_pair_at_ns_P`);
* `ldp_decodeExecute_spairY`: the same at `I := LoadTableInv r₀ pubMem ∧ Y`, read pair discharged,
  `PairAlignedInScopeAtP` and `AccRegsOk` asked at `LoadTableInv ∧ Y` states;
* `ldp_decodeExecute_spairW`: the same at any invariant `I` giving per-state `LoadReady`, with
  `WalkRegsEq` of related pairs (no `LoadTableInv` baseline; fits the CT0 chain labels, whose
  public list omits `_EDSCR`), through `memReadP_spairAtE_dischargedW` and the O11-load pairs
  `ModelIface.Step.TwoRun.MemReadPPairW`;
* `LdpScope.LdpScope pubMem va`: `LoadReady`, `AccRegsOk` and `PairAlignedInScopeAtP va 16 true`,
  with its frames inside the LDP step (`ldpScope_regs_mem`, `ldpScope_occ`, `ldpScope_see`,
  `ldpScope_writeX64`, `ldpScope_applyUpdate` for the read's or fetch's access-flag write);
* `memReadP_spairAtE_dischargedY`, `decodeExecute_spair_of_sruleE_R`;
* `PairReadScopeAF.pairReadScope_applyUpdate`: `PairAlignedInScopeAtP` (one quantity or two halves)
  survives a read walk's access-flag update: the `hYup` for a `Y` that pins the data VA's scope.
  `AFStep` and `pairReadScope_of_afStep` are the step relation behind it.
These replace `ldp_decodeExecute_spair` at the CT0 LDP words (0, 1, 12, 15 of `lessThanBit`). That
rule's start invariant must give `UserReady` and survive the decode's `SEE` write, so it is empty.
O9b for CT0 needs the per-word instances (`CT0WLdp`); these rules alone do not discharge it.
Not a CT0 claim; D2049 witness owed (`o9b_spairY_nonvacuous` at `stK`, after repin): the
rules here are OPEN in `docs/ct/CT0-O9B-LDP-OPEN.md` until that witness is reviewed.
-/

public section

export IsaWitness.Release.TwoRun (ldp_decodeExecute_spairR ldp_decodeExecute_spairY
  memReadP_spairAtE_dischargedY decodeExecute_spair_of_sruleE_R ldp_decodeExecute_spairW
  memReadP_spairAtE_dischargedW LoadReady)
export IsaWitness.Release.TwoRun.LdpScope (LdpScope ldpScope_regs_mem ldpScope_occ ldpScope_see
  ldpScope_writeX64 ldpScope_applyUpdate cfg_of_ldpScope)
export IsaWitness.Release.TwoRun.PairReadScopeAF (pairReadScope_applyUpdate pairReadScope_of_afStep
  AFStep afStep_self_leaf translate_read_update_spec)
