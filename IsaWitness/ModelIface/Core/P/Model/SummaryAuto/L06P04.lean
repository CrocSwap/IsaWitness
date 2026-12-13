module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03

/-! SummaryAuto summaries: 20 functions at call-depth level 6, about 3 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-6 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_EL2Enabled,
  ArmFull.Functions.AArch32_FaultSyndrome,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7,
  ArmFull.Functions.CPYOptionA,
  ArmFull.Functions.GetPendingPhysicalSError,
  ArmFull.Functions.InsertIESBBeforeException,
  ArmFull.Functions.IsSecureBelowEL3,
  ArmFull.Functions.MemHasTransactionalAccess,
  ArmFull.Functions.NonSecureOnlyImplementation,
  ArmFull.Functions.SETOptionA,
  ArmFull.Functions.__UNKNOWN_TLBLine,
  ArmFull.Functions.__get_FPCR,
  ArmFull.Functions.__get_PMCR,
  ArmFull.Functions.__get_SCTLR_NS,
  ArmFull.Functions.__set_PMSNEVFR_EL1,
  ArmFull.Functions.__set_SCTLR_EL1
]
