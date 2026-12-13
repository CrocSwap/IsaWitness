module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21

/-! SummaryAuto summaries: 34 functions at call-depth level 2, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_TTWalkMECID,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_6fb8f8a119c2917d,
  ArmFull.Functions.BFRound,
  ArmFull.Functions.ErrorIsContained,
  ArmFull.Functions.HaveBit128PMULLExt,
  ArmFull.Functions.HaveDGHExt,
  ArmFull.Functions.HaveFrintExt,
  ArmFull.Functions.HaveIDSExt,
  ArmFull.Functions.HavePFAR,
  ArmFull.Functions.HaveRASExt,
  ArmFull.Functions.HaveSHA1Ext,
  ArmFull.Functions.HaveSM3Ext,
  ArmFull.Functions.HaveSmallTranslationTableExt,
  ArmFull.Functions.ICH_AP0R_SysRegRead32_f7de8d51fc141ec6,
  ArmFull.Functions.ICH_AP0R_SysRegWrite32_e8e0b6211baf6183,
  ArmFull.Functions.__UNKNOWN_Shareability,
  ArmFull.Functions.__set_selected_PMEVTYPER,
  ArmFull.Functions.execute_aarch32_instrs_SEVL_Op_A_txt,
  ArmFull.Functions.undefined_ExecutionCntxt,
  ArmFull.Functions.AArch32_PAROuterAttrs,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df,
  ArmFull.Functions.HaveBRBEv1p1,
  ArmFull.Functions.HaveCommonNotPrivateTransExt,
  ArmFull.Functions.HaveFeatXS,
  ArmFull.Functions.HaveLRCPC3Ext,
  ArmFull.Functions.HaveMTEAsymFaultExt,
  ArmFull.Functions.HaveSM4Ext,
  ArmFull.Functions.HaveSVE2SM4,
  ArmFull.Functions.HaveSelfHostedTrace,
  ArmFull.Functions.ResetExternalDebugRegisters,
  ArmFull.Functions.TLBIPRange,
  ArmFull.Functions.UnsignedSat,
  ArmFull.Functions.__set_CNTP_CTL_NS,
  ArmFull.Functions.execute_aarch32_instrs_SB_Op_A_txt
]
