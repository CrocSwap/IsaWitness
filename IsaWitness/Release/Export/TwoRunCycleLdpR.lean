/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CycleDecLdpR
public import IsaWitness.Release.TwoRun.PairReadScopeAF
public import IsaWitness.Release.TwoRun.MemReadPProofW
public import IsaWitness.Release.TwoRun.LdpScope

/-! Paired read scope, access flags and lifting through a fault relation. -/

public section

export IsaWitness.Release.TwoRun (
  memReadP_spairAtE_dischargedY decodeExecute_spair_of_sruleE_R
  memReadP_spairAtE_dischargedW LoadReady)
export IsaWitness.Release.TwoRun.LdpScope (LdpScope ldpScope_regs_mem ldpScope_occ ldpScope_see
  ldpScope_writeX64 ldpScope_applyUpdate cfg_of_ldpScope)
export IsaWitness.Release.TwoRun.PairReadScopeAF (pairReadScope_applyUpdate pairReadScope_of_afStep
  AFStep afStep_self_leaf translate_read_update_spec)
