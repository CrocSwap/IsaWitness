module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P15
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P15

/-! SummaryAuto summaries: 25 functions at call-depth level 5, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-5 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e,
  ArmFull.Functions.AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a,
  ArmFull.Functions.AlignmentFault,
  ArmFull.Functions.CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32,
  ArmFull.Functions.ExclusiveFault,
  ArmFull.Functions.GetTimestamp,
  ArmFull.Functions.ImpDefInt,
  ArmFull.Functions.NoFault,
  ArmFull.Functions.RMR_EL3_SysRegRead_412ca53e076c7a6e,
  ArmFull.Functions.RMR_EL3_SysRegWrite_d2303115883d7964,
  ArmFull.Functions.S1DecodeMemAttrs,
  ArmFull.Functions.SPSRWriteByInstr,
  ArmFull.Functions.__UNKNOWN_FaultRecord,
  ArmFull.Functions.execute_aarch64_instrs_integer_logical_shiftedreg
]
