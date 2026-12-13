module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21

/-! SummaryAuto summaries: 35 functions at call-depth level 2, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_SettingAccessFlagPermitted,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_a45d1ca97a349f4b,
  ArmFull.Functions.ConditionPassed,
  ArmFull.Functions.FirstActive,
  ArmFull.Functions.Have52BitVAExt,
  ArmFull.Functions.HaveE0PDExt,
  ArmFull.Functions.HaveFeatCLRBHB,
  ArmFull.Functions.HaveMPAMExt,
  ArmFull.Functions.HaveMTE4Ext,
  ArmFull.Functions.HaveSME,
  ArmFull.Functions.HaveStatisticalProfilingv1p4,
  ArmFull.Functions.ICH_AP1R_SysRegRead32_21b1b518e28be46b,
  ArmFull.Functions.ICH_AP1R_SysRegWrite32_100dab3ceee19d37,
  ArmFull.Functions.IsSynchronizablePhysicalSErrorPending,
  ArmFull.Functions.ReportErrorAsIMPDEF,
  ArmFull.Functions.SignedSat,
  ArmFull.Functions.undefined_S1TTWParams,
  ArmFull.Functions.AArch32_IsExclusiveVA,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_fa89039688bc4bb9,
  ArmFull.Functions.DecodeRegShift,
  ArmFull.Functions.DecodeSW,
  ArmFull.Functions.EncodeSDFSC,
  ArmFull.Functions.HaveDoubleFault2Ext,
  ArmFull.Functions.HaveExtendedExecuteNeverExt,
  ArmFull.Functions.HaveNoSecurePMUDisableOverride,
  ArmFull.Functions.HavePANExt,
  ArmFull.Functions.HaveQRDMLAHExt,
  ArmFull.Functions.HaveTHExt,
  ArmFull.Functions.Havev8p8Debug,
  ArmFull.Functions.MatMulAdd,
  ArmFull.Functions.SatQ,
  ArmFull.Functions.SetPSTATE_SM,
  ArmFull.Functions.Shift_C,
  ArmFull.Functions.get_R,
  ArmFull.Functions.undefined_PhysMemRetStatus
]
