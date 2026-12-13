module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03

/-! SummaryAuto summaries: 19 functions at call-depth level 6, about 3 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-6 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_HaveS1TG,
  ArmFull.Functions.AArch64_S1DirectBasePermissions,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492,
  ArmFull.Functions.BRBEBranchOnISB,
  ArmFull.Functions.CPYFOptionA,
  ArmFull.Functions.EL3SDDUndefPriority,
  ArmFull.Functions.JMCR_SysRegWrite32_5cdfe87c581e3185,
  ArmFull.Functions.JOSCR_SysRegWrite32_88e20b8662c98b9c,
  ArmFull.Functions.__get_FPEXC32_EL2,
  ArmFull.Functions.__get_SCTLR,
  ArmFull.Functions.__get_SCTLR_S,
  ArmFull.Functions.__set_FPCR,
  ArmFull.Functions.__set_FPEXC32_EL2,
  ArmFull.Functions.__set_SCTLR_EL2,
  ArmFull.Functions.decode_aarch32_instrs_SSBB_T1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_TSB_T1enc_A_txt
]
