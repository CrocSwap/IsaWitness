module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P05
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P05

/-! SummaryAuto summaries: 28 functions at call-depth level 11, about 5 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-11 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_PEErrorState,
  ArmFull.Functions.AArch64_S1NextWalkStateTable,
  ArmFull.Functions.ExternalDebugInterruptsDisabled,
  ArmFull.Functions.IsSCTLR2EL1Enabled,
  ArmFull.Functions.MismatchedCpySetTargetEL,
  ArmFull.Functions.StatisticalProfilingEnabled__1,
  ArmFull.Functions.StoreOnlyTagCheckingEnabled,
  ArmFull.Functions.TLBIP_RVAE3IS_SysOpsWrite128_46b2dc8d96c6ca59,
  ArmFull.Functions.TLBIP_RVAE3_SysOpsWrite128_c37498e172f8a592,
  ArmFull.Functions.TLBIP_RVALE3IS_SysOpsWrite128_46d9aa7cf0e1fea9,
  ArmFull.Functions.TLBIP_RVALE3OS_SysOpsWrite128_4554dd46823f3440,
  ArmFull.Functions.TLBIP_RVALE3OS_SysOpsWrite128_49511edcb37be47c,
  ArmFull.Functions.TLBIP_RVALE3_SysOpsWrite128_adcd898f13a55f9e,
  ArmFull.Functions.TLBIP_VAE3IS_SysOpsWrite128_41a3b7f5eb2783af,
  ArmFull.Functions.TLBIP_VAE3_SysOpsWrite128_46537a58be020b54,
  ArmFull.Functions.TLBIP_VALE3OS_SysOpsWrite128_e22bb7777364db32,
  ArmFull.Functions.TLBI_ALLE3IS_SysOpsWrite_f68dcd86f3998afd,
  ArmFull.Functions.TLBI_ALLE3OS_SysOpsWrite_f5180bd2c6904111,
  ArmFull.Functions.TLBI_ALLE3_SysOpsWrite_f67a5db4b11c6ca5,
  ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_61186878beebdd00,
  ArmFull.Functions.TLBI_RVAE3_SysOpsWrite_aa377993d94b4c2a,
  ArmFull.Functions.TLBI_RVALE3IS_SysOpsWrite_879fb376d7b6807d,
  ArmFull.Functions.TLBI_RVALE3OS_SysOpsWrite_bdb9e7fcdda16e82,
  ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_b1a90c282b7de961,
  ArmFull.Functions.TLBI_VAE3_SysOpsWrite_41a4620adcceb248,
  ArmFull.Functions.TLBI_VALE3_SysOpsWrite_6432751b5694bad8,
  ArmFull.Functions.decode_aarch32_instrs_DMB_T1enc_A_txt,
  ArmFull.Functions.genPARTID
]
