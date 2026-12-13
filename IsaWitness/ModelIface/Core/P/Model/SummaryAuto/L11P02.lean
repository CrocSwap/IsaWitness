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
  ArmFull.Functions.AArch32_WriteModeByInstr,
  ArmFull.Functions.AArch64_NSS2TTWParams,
  ArmFull.Functions.AArch64_S1NextWalkStateTable,
  ArmFull.Functions.AArch64_SS2TTWParams,
  ArmFull.Functions.CurrentSecurityState,
  ArmFull.Functions.IllegalExceptionReturn,
  ArmFull.Functions.IsTCR2EL1Enabled,
  ArmFull.Functions.S1TranslationRegime,
  ArmFull.Functions.StoreOnlyTagCheckingEnabled,
  ArmFull.Functions.TLBIP_RVAE3OS_SysOpsWrite128_2d1acd5b6076c150,
  ArmFull.Functions.TLBIP_RVAE3_SysOpsWrite128_c37498e172f8a592,
  ArmFull.Functions.TLBIP_RVALE3OS_SysOpsWrite128_4554dd46823f3440,
  ArmFull.Functions.TLBIP_RVALE3_SysOpsWrite128_adcd898f13a55f9e,
  ArmFull.Functions.TLBIP_VAE3OS_SysOpsWrite128_0bd4cb2b344ca9a6,
  ArmFull.Functions.TLBIP_VAE3_SysOpsWrite128_46537a58be020b54,
  ArmFull.Functions.TLBIP_VALE3OS_SysOpsWrite128_e22bb7777364db32,
  ArmFull.Functions.TLBIP_VALE3_SysOpsWrite128_da83d084586f123a,
  ArmFull.Functions.TLBI_ALLE3OS_SysOpsWrite_7d60d9e9832a86fc,
  ArmFull.Functions.TLBI_ALLE3_SysOpsWrite_f67a5db4b11c6ca5,
  ArmFull.Functions.TLBI_RVAE3OS_SysOpsWrite_51cc3eac56f81d7f,
  ArmFull.Functions.TLBI_RVAE3_SysOpsWrite_aa377993d94b4c2a,
  ArmFull.Functions.TLBI_RVALE3OS_SysOpsWrite_ac643f4910daad7d,
  ArmFull.Functions.TLBI_RVALE3_SysOpsWrite_c0f76daa7c4a5790,
  ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_1c55c5510bb06701,
  ArmFull.Functions.TLBI_VAE3_SysOpsWrite_41a4620adcceb248,
  ArmFull.Functions.TLBI_VALE3IS_SysOpsWrite_dae432255a8b0524,
  ArmFull.Functions.TLBI_VALE3_SysOpsWrite_6432751b5694bad8,
  ArmFull.Functions.decode_aarch32_instrs_DMB_A1enc_A_txt,
  ArmFull.Functions.execute_aarch64_instrs_system_tme_tcommit,
  ArmFull.Functions.genPMG
]
