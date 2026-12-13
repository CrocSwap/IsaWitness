module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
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
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P05
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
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
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L10P05

/-! SummaryAuto summaries: 30 functions at call-depth level 11, about 5 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-11 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ClearEventCounters,
  ArmFull.Functions.AArch64_GetS2TLBContext,
  ArmFull.Functions.AArch64_NSS2TTWParams,
  ArmFull.Functions.AArch64_S1TTWParamsEL2,
  ArmFull.Functions.AArch64_SS2TTWParams,
  ArmFull.Functions.AltPIdRealm,
  ArmFull.Functions.AltPIdSecure,
  ArmFull.Functions.CurrentSecurityState,
  ArmFull.Functions.IllegalExceptionReturn,
  ArmFull.Functions.IsInHost,
  ArmFull.Functions.TLBIP_RVAE3OS_SysOpsWrite128_2d1acd5b6076c150,
  ArmFull.Functions.TLBIP_RVAE3OS_SysOpsWrite128_33932d5a554256a9,
  ArmFull.Functions.TLBIP_RVAE3_SysOpsWrite128_66b8dabb6e1234b5,
  ArmFull.Functions.TLBIP_VAE3IS_SysOpsWrite128_436ad5bd6c95d188,
  ArmFull.Functions.TLBIP_VAE3OS_SysOpsWrite128_0bd4cb2b344ca9a6,
  ArmFull.Functions.TLBIP_VALE3IS_SysOpsWrite128_c86e34b8232f3903,
  ArmFull.Functions.TLBIP_VALE3IS_SysOpsWrite128_df84b0484150f9e9,
  ArmFull.Functions.TLBIP_VALE3OS_SysOpsWrite128_f558b9d9636e92e8,
  ArmFull.Functions.TLBIP_VALE3_SysOpsWrite128_48fc2e32848138c0,
  ArmFull.Functions.TLBI_ALLE3OS_SysOpsWrite_7d60d9e9832a86fc,
  ArmFull.Functions.TLBI_RVAE3IS_SysOpsWrite_e7bda4e5b52e0dd2,
  ArmFull.Functions.TLBI_RVAE3OS_SysOpsWrite_51cc3eac56f81d7f,
  ArmFull.Functions.TLBI_RVAE3_SysOpsWrite_9115183869722fc4,
  ArmFull.Functions.TLBI_RVALE3_SysOpsWrite_14a8b6cb081a1329,
  ArmFull.Functions.TLBI_RVALE3_SysOpsWrite_c0f76daa7c4a5790,
  ArmFull.Functions.TLBI_VAE3IS_SysOpsWrite_067b7469c1e1bb6d,
  ArmFull.Functions.TLBI_VAE3OS_SysOpsWrite_1c55c5510bb06701,
  ArmFull.Functions.TLBI_VALE3OS_SysOpsWrite_767bde9c297cce04,
  ArmFull.Functions.TLBI_VALE3_SysOpsWrite_eb6afd5e3f195389,
  ArmFull.Functions.genPMG
]
