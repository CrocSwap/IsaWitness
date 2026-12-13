module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P02
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P02

/-! SummaryAuto summaries: 29 functions at call-depth level 11, about 9 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-11 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ClearEventCounters,
  ArmFull.Functions.AArch64_PEErrorState,
  ArmFull.Functions.AArch64_S1TTWParamsEL2,
  ArmFull.Functions.AltPIdRealm,
  ArmFull.Functions.ExternalDebugInterruptsDisabled,
  ArmFull.Functions.IsInHost,
  ArmFull.Functions.MismatchedCpySetTargetEL,
  ArmFull.Functions.SecurityStateForRegime,
  ArmFull.Functions.TLBIP_RVAE3IS_SysOpsWrite128_46b2dc8d96c6ca59,
  ArmFull.Functions.TLBIP_RVAE3OS_SysOpsWrite128_33932d5a554256a9,
  ArmFull.Functions.TLBIP_RVALE3IS_SysOpsWrite128_2e388db98e6348e6,
  ArmFull.Functions.TLBIP_RVALE3OS_SysOpsWrite128_49511edcb37be47c,
  ArmFull.Functions.TLBIP_VAE3IS_SysOpsWrite128_41a3b7f5eb2783af,
  ArmFull.Functions.TLBIP_VAE3OS_SysOpsWrite128_7791c494d2ef59ef,
  ArmFull.Functions.TLBIP_VALE3IS_SysOpsWrite128_c86e34b8232f3903,
  ArmFull.Functions.TLBIP_VALE3OS_SysOpsWrite128_f558b9d9636e92e8,
  ArmFull.Functions.TLBI_ALLE3IS_SysOpsWrite_95e13b1ef487429e,
  ArmFull.Functions.TLBI_ALLE3OS_SysOpsWrite_f5180bd2c6904111,
  ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_61186878beebdd00,
  ArmFull.Functions.TLBI_RVAE3OS_SysOpsWrite_b68e938dbaed6553,
  ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80,
  ArmFull.Functions.TLBI_RVALE3OS_SysOpsWrite_bdb9e7fcdda16e82,
  ArmFull.Functions.TLBI_VAE3IS_SysOpsWrite_067b7469c1e1bb6d,
  ArmFull.Functions.TLBI_VAE3_SysOpsWrite_de8987d56f578140,
  ArmFull.Functions.TLBI_VALE3OS_SysOpsWrite_767bde9c297cce04,
  ArmFull.Functions.TLBI_VALE3_SysOpsWrite_eb6afd5e3f195389,
  ArmFull.Functions.decode_aarch32_instrs_DMB_T1enc_A_txt,
  ArmFull.Functions.execute_aarch64_instrs_system_tme_ttest,
  ArmFull.Functions.getISR
]
