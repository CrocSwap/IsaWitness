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
  ArmFull.Functions.AArch64_S2DirectBasePermissions,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_1aa3b39d45f679b5,
  ArmFull.Functions.BFRound,
  ArmFull.Functions.DecodeRegExtend,
  ArmFull.Functions.GPTL0Size,
  ArmFull.Functions.Have128BitDescriptorExt,
  ArmFull.Functions.HaveAArch32BF16Ext,
  ArmFull.Functions.HaveDGHExt,
  ArmFull.Functions.HaveFP16MulNoRoundingToFP32Ext,
  ArmFull.Functions.HaveFeatWFxT,
  ArmFull.Functions.HaveMTEAsyncExt,
  ArmFull.Functions.HavePMUv3p4,
  ArmFull.Functions.HaveSME2p1,
  ArmFull.Functions.HaveSmallTranslationTableExt,
  ArmFull.Functions.ICH_AP0R_SysRegRead32_f7de8d51fc141ec6,
  ArmFull.Functions.LastActiveElement,
  ArmFull.Functions.Restarting,
  ArmFull.Functions.TLBIncludesGPT,
  ArmFull.Functions.__get_OSDLR_EL1,
  ArmFull.Functions.set_R,
  ArmFull.Functions.AArch64_HaveHPDExt,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9c52ba86b79d6d1b,
  ArmFull.Functions.C27bSelect,
  ArmFull.Functions.DecodePPS,
  ArmFull.Functions.GCSPCRSelected,
  ArmFull.Functions.HaveBRBEv1p1,
  ArmFull.Functions.HaveEL,
  ArmFull.Functions.HaveFeatLS64_ACCDATA,
  ArmFull.Functions.HaveLRCPC3Ext,
  ArmFull.Functions.HavePMUv3,
  ArmFull.Functions.HaveSM4Ext,
  ArmFull.Functions.HaveSVEFP64MatMulExt,
  ArmFull.Functions.Havev8p8Debug,
  ArmFull.Functions.IsExternalSyncAbort__1,
  ArmFull.Functions.execute_aarch32_instrs_CSDB_Op_A_txt,
  ArmFull.Functions.undefined_TLBIRecord
]
