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

/-! SummaryAuto summaries: 40 functions at call-depth level 2, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_ExceptionClass,
  ArmFull.Functions.AArch64_SettingAccessFlagPermitted,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_74ccc6eecceec9f9,
  ArmFull.Functions.ComputePACIMPDEF,
  ArmFull.Functions.ELR_set,
  ArmFull.Functions.HaveAESExt,
  ArmFull.Functions.HaveDoPD,
  ArmFull.Functions.HaveFeatCLRBHB,
  ArmFull.Functions.HaveFrintExt,
  ArmFull.Functions.HaveMTEStoreOnlyExt,
  ArmFull.Functions.HaveRME,
  ArmFull.Functions.HaveSSBSExt,
  ArmFull.Functions.HaveStatisticalProfilingv1p4,
  ArmFull.Functions.ICH_AP1R_SysRegRead32_21b1b518e28be46b,
  ArmFull.Functions.MemSetParametersIllformedE,
  ArmFull.Functions.Reverse,
  ArmFull.Functions.TweakShuffle,
  ArmFull.Functions.__get_selected_PMEVCNTR,
  ArmFull.Functions.undefined_ExecutionCntxt,
  ArmFull.Functions.AArch64_S1POR,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_fa89039688bc4bb9,
  ArmFull.Functions.ChooseRandomNonExcludedTag,
  ArmFull.Functions.DecodeRegShift,
  ArmFull.Functions.GetAccumulatedFPExceptions,
  ArmFull.Functions.HaveCommonNotPrivateTransExt,
  ArmFull.Functions.HaveFP16Ext,
  ArmFull.Functions.HaveFeatTIDCP1,
  ArmFull.Functions.HaveMTEAsymFaultExt,
  ArmFull.Functions.HavePMUv3p5,
  ArmFull.Functions.HaveSMEB16B16,
  ArmFull.Functions.HaveStage2MemAttrControl,
  ArmFull.Functions.ICH_AP0R_SysRegRead32_fa5d134ae7836c23,
  ArmFull.Functions.LocalTimeoutEvent,
  ArmFull.Functions.MaxImplementedVL,
  ArmFull.Functions.Q_read,
  ArmFull.Functions.SCTLR_read,
  ArmFull.Functions.SoftwareStep_DidNotStep,
  ArmFull.Functions.UnsignedSat,
  ArmFull.Functions.__UNKNOWN_VARange,
  ArmFull.Functions.execute_aarch64_instrs_system_barriers_sb
]
