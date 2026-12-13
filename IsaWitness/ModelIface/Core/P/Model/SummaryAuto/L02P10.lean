module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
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
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21

/-! SummaryAuto summaries: 33 functions at call-depth level 2, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_ReportedInnerAttrs,
  ArmFull.Functions.AArch64_RandomTag,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_bc26fe69d64e9fcd,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3,
  ArmFull.Functions.ConstPACField,
  ArmFull.Functions.FaultIsCorrected,
  ArmFull.Functions.HaveCSSC,
  ArmFull.Functions.HaveFeatMOPS,
  ArmFull.Functions.HaveFlagFormatExt,
  ArmFull.Functions.HavePMUv3p7,
  ArmFull.Functions.HaveRME,
  ArmFull.Functions.HaveSVEFP32MatMulExt,
  ArmFull.Functions.HaveSecureEL2Ext,
  ArmFull.Functions.ICH_AP1R_SysRegWrite32_9d0709acdf26e0db,
  ArmFull.Functions.NoneActive,
  ArmFull.Functions.TLBIncludesGPT,
  ArmFull.Functions.__UNKNOWN_PASpace,
  ArmFull.Functions.__get_OSDLR_EL1,
  ArmFull.Functions.AArch64_S2OverlayPermissions,
  ArmFull.Functions.DecodePASpace,
  ArmFull.Functions.HaveAtomicExt,
  ArmFull.Functions.HaveBlockBBM,
  ArmFull.Functions.HaveFPAC,
  ArmFull.Functions.HaveIESB,
  ArmFull.Functions.HaveLSE2Ext,
  ArmFull.Functions.HaveSHA512Ext,
  ArmFull.Functions.HaveSVE2PMULL128,
  ArmFull.Functions.HaveSVEFP64MatMulExt,
  ArmFull.Functions.T32ExpandImm_C,
  ArmFull.Functions.TweakInvShuffle,
  ArmFull.Functions.VirtualFIQPending,
  ArmFull.Functions.undefined_TLBIRecord
]
