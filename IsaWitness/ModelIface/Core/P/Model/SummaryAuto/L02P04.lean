module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17

/-! SummaryAuto summaries: 36 functions at call-depth level 2, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_EncodeAsyncErrorSyndrome,
  ArmFull.Functions.AArch64_S2IndirectBasePermissions,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad,
  ArmFull.Functions.CeilPow2,
  ArmFull.Functions.DecodeShift,
  ArmFull.Functions.GetNreg,
  ArmFull.Functions.Have52BitVAExt,
  ArmFull.Functions.HaveBF16Ext,
  ArmFull.Functions.HaveECVExt,
  ArmFull.Functions.HaveFeatLS64,
  ArmFull.Functions.HaveInt8MatMulExt,
  ArmFull.Functions.HavePACQARMA5Auth,
  ArmFull.Functions.HaveRASExt,
  ArmFull.Functions.HaveSMEFullA64,
  ArmFull.Functions.HaveStatisticalProfilingv1p1,
  ArmFull.Functions.ICH_AP0R_SysRegWrite32_e8e0b6211baf6183,
  ArmFull.Functions.MemCpyParametersIllformedM,
  ArmFull.Functions.ReportErrorAsUncategorized,
  ArmFull.Functions.StateIsRecoverable,
  ArmFull.Functions.__UNKNOWN_Shareability,
  ArmFull.Functions.execute_aarch64_instrs_system_barriers_dmb,
  ArmFull.Functions.AArch32_IsExclusiveVA,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_906fb8ee06808f75,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc,
  ArmFull.Functions.DecodePASpace,
  ArmFull.Functions.FPExpA,
  ArmFull.Functions.HaveBlockBBM,
  ArmFull.Functions.HaveExtendedExecuteNeverExt,
  ArmFull.Functions.HaveFeatNMI,
  ArmFull.Functions.HaveMPAMv0p1Ext,
  ArmFull.Functions.HavePMUv3TH,
  ArmFull.Functions.HaveSME2,
  ArmFull.Functions.HaveSelfHostedTrace,
  ArmFull.Functions.ICH_AP0R_SysRegRead32_941887291ce9d9ce,
  ArmFull.Functions.LastActive,
  ArmFull.Functions.execute_aarch32_instrs_SSBB_Op_A_txt
]
