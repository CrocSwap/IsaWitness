module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P05
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P05

/-! SummaryAuto summaries: 29 functions at call-depth level 11, about 5 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-11 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_PMUSwIncrement,
  ArmFull.Functions.AArch32_WriteModeByInstr,
  ArmFull.Functions.AArch64_PMUSwIncrement,
  ArmFull.Functions.AArch64_S1TTWParamsEL20,
  ArmFull.Functions.GCSEnabled,
  ArmFull.Functions.IsTCR2EL1Enabled,
  ArmFull.Functions.PMUCounterMask,
  ArmFull.Functions.S1TranslationRegime,
  ArmFull.Functions.SecurityStateForRegime,
  ArmFull.Functions.TLBIP_RVAE3IS_SysOpsWrite128_b118fa02f013962a,
  ArmFull.Functions.TLBIP_RVALE3IS_SysOpsWrite128_2e388db98e6348e6,
  ArmFull.Functions.TLBIP_RVALE3_SysOpsWrite128_6d1241c816962fe5,
  ArmFull.Functions.TLBIP_VAE3OS_SysOpsWrite128_7791c494d2ef59ef,
  ArmFull.Functions.TLBIP_VAE3_SysOpsWrite128_2fd14fc00c09a0fd,
  ArmFull.Functions.TLBIP_VALE3_SysOpsWrite128_da83d084586f123a,
  ArmFull.Functions.TLBI_ALLE3IS_SysOpsWrite_95e13b1ef487429e,
  ArmFull.Functions.TLBI_ALLE3_SysOpsWrite_154b769b60a9a83a,
  ArmFull.Functions.TLBI_RVAE3OS_SysOpsWrite_b68e938dbaed6553,
  ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_7257c0dcb24e4a80,
  ArmFull.Functions.TLBI_RVALE3OS_SysOpsWrite_ac643f4910daad7d,
  ArmFull.Functions.TLBI_VAE3IS_SysOpsWrite_26beb941bc870811,
  ArmFull.Functions.TLBI_VAE3_SysOpsWrite_de8987d56f578140,
  ArmFull.Functions.TLBI_VALE3IS_SysOpsWrite_4c94c8515b6e4dd8,
  ArmFull.Functions.TLBI_VALE3IS_SysOpsWrite_dae432255a8b0524,
  ArmFull.Functions.TLBI_VALE3OS_SysOpsWrite_af6269968bb4ec2c,
  ArmFull.Functions.decode_aarch32_instrs_DMB_A1enc_A_txt,
  ArmFull.Functions.execute_aarch64_instrs_system_tme_tcommit,
  ArmFull.Functions.execute_aarch64_instrs_system_tme_ttest,
  ArmFull.Functions.getISR
]
