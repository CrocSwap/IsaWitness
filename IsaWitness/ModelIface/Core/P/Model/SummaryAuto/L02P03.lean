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

/-! SummaryAuto summaries: 37 functions at call-depth level 2, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_bc26fe69d64e9fcd,
  ArmFull.Functions.BFUnpack,
  ArmFull.Functions.DecodeSDFAttr,
  ArmFull.Functions.GetCurrentEXLOCKEN,
  ArmFull.Functions.Have52BitIPAAndPASpaceExt,
  ArmFull.Functions.HaveAArch32Int8MatMulExt,
  ArmFull.Functions.HaveDOTPExt,
  ArmFull.Functions.HaveFPACCombined,
  ArmFull.Functions.HaveFlagFormatExt,
  ArmFull.Functions.HaveMTEExt,
  ArmFull.Functions.HavePACQARMA3Auth,
  ArmFull.Functions.HavePMUv3p7,
  ArmFull.Functions.HaveSMEF16F16,
  ArmFull.Functions.HaveStatisticalProfiling,
  ArmFull.Functions.ICH_AP0R_SysRegWrite32_0687237dd975d38e,
  ArmFull.Functions.LookUpRIndex,
  ArmFull.Functions.MemCpyDirectionChoice,
  ArmFull.Functions.ReportErrorAsUER,
  ArmFull.Functions.SoftwareStep_SteppedEX,
  ArmFull.Functions.__UNKNOWN_PASpace,
  ArmFull.Functions.execute_aarch32_instrs_SEVL_Op_A_txt,
  ArmFull.Functions.AArch32_HaveHPDExt,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_8025c4d237ad3c30,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_ad5b87d3125380af,
  ArmFull.Functions.DecodeImmShift,
  ArmFull.Functions.FPDecodeRM,
  ArmFull.Functions.HaveAArch32EL,
  ArmFull.Functions.HaveBTIExt,
  ArmFull.Functions.HaveEnhancedPAC2,
  ArmFull.Functions.HaveFeatMEC,
  ArmFull.Functions.HaveLSE2Ext,
  ArmFull.Functions.HavePACQARMA5Generic,
  ArmFull.Functions.HaveSHA256Ext,
  ArmFull.Functions.HaveSVE2SM4,
  ArmFull.Functions.HaveUAOExt,
  ArmFull.Functions.IsASEInstruction,
  ArmFull.Functions.execute_aarch32_instrs_SB_Op_A_txt
]
