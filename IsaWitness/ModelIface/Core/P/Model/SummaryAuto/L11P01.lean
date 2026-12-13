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

/-! SummaryAuto summaries: 30 functions at call-depth level 11, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-11 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_PMUSwIncrement,
  ArmFull.Functions.AArch64_GetS2TLBContext,
  ArmFull.Functions.AArch64_PMUSwIncrement,
  ArmFull.Functions.AArch64_S1TTWParamsEL20,
  ArmFull.Functions.AltPIdSecure,
  ArmFull.Functions.GCSEnabled,
  ArmFull.Functions.IsSCTLR2EL1Enabled,
  ArmFull.Functions.PMUCounterMask,
  ArmFull.Functions.StatisticalProfilingEnabled__1,
  ArmFull.Functions.TLBIP_RVAE3IS_SysOpsWrite128_b118fa02f013962a,
  ArmFull.Functions.TLBIP_RVAE3_SysOpsWrite128_66b8dabb6e1234b5,
  ArmFull.Functions.TLBIP_RVALE3IS_SysOpsWrite128_46d9aa7cf0e1fea9,
  ArmFull.Functions.TLBIP_RVALE3_SysOpsWrite128_6d1241c816962fe5,
  ArmFull.Functions.TLBIP_VAE3IS_SysOpsWrite128_436ad5bd6c95d188,
  ArmFull.Functions.TLBIP_VAE3_SysOpsWrite128_2fd14fc00c09a0fd,
  ArmFull.Functions.TLBIP_VALE3IS_SysOpsWrite128_df84b0484150f9e9,
  ArmFull.Functions.TLBIP_VALE3_SysOpsWrite128_48fc2e32848138c0,
  ArmFull.Functions.TLBI_ALLE3IS_SysOpsWrite_f68dcd86f3998afd,
  ArmFull.Functions.TLBI_ALLE3_SysOpsWrite_154b769b60a9a83a,
  ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2,
  ArmFull.Functions.TLBI_RVAE3_SysOpsWrite_9115183869722fc4,
  ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_879fb376d7b6807d,
  ArmFull.Functions.TLBI_RVALE3_SysOpsWrite_14a8b6cb081a1329,
  ArmFull.Functions.TLBI_VAE3IS_SysOpsWrite_26beb941bc870811,
  ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_b1a90c282b7de961,
  ArmFull.Functions.TLBI_VALE3IS_SysOpsWrite_4c94c8515b6e4dd8,
  ArmFull.Functions.TLBI_VALE3OS_SysOpsWrite_af6269968bb4ec2c,
  ArmFull.Functions.TargetSecurityState,
  ArmFull.Functions.execute_aarch32_instrs_DSB_Op_A_txt,
  ArmFull.Functions.genPARTID
]
