module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03

/-! SummaryAuto summaries: 19 functions at call-depth level 6, about 3 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-6 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ContiguousBitFaults,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f,
  ArmFull.Functions.ConditionSyndrome,
  ArmFull.Functions.CreateAddressDescriptor,
  ArmFull.Functions.DBGDTR_EL0_read__1,
  ArmFull.Functions.DCInstNeedsTranslation,
  ArmFull.Functions.DebugWriteExternalAbort,
  ArmFull.Functions.IsSErrorEdgeTriggered,
  ArmFull.Functions.__IMPDEF_integer,
  ArmFull.Functions.__get_FPSCR,
  ArmFull.Functions.__get_PMSDSFR_EL1,
  ArmFull.Functions.__get_PMSNEVFR_EL1,
  ArmFull.Functions.__get_SCTLR_EL1,
  ArmFull.Functions.__set_SCTLR_NS,
  ArmFull.Functions.decode_aarch32_instrs_PSSBB_T1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_SB_T1enc_A_txt
]
