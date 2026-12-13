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
  ArmFull.Functions.AArch32_ReportedInnerAttrs,
  ArmFull.Functions.AArch64_TTWalkMECID,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_9d4925d599bf21f3,
  ArmFull.Functions.ConditionPassed,
  ArmFull.Functions.ElemFFR_read,
  ArmFull.Functions.HaveAccessFlagUpdateExt,
  ArmFull.Functions.HaveDoubleFaultExt,
  ArmFull.Functions.HaveFeatEBEP,
  ArmFull.Functions.HaveGTGExt,
  ArmFull.Functions.HaveNVExt,
  ArmFull.Functions.HaveS1POExt,
  ArmFull.Functions.HaveSVE2,
  ArmFull.Functions.HaveSysReg128,
  ArmFull.Functions.ICH_AP1R_SysRegWrite32_100dab3ceee19d37,
  ArmFull.Functions.MemSetZeroSizeCheck,
  ArmFull.Functions.S2CombineS1AttrHints,
  ArmFull.Functions.UnsignedRecipEstimate,
  ArmFull.Functions.__set_CNTHP_CTL,
  ArmFull.Functions.undefined_GPCFRecord,
  ArmFull.Functions.AArch64_S2InconsistentSL,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5,
  ArmFull.Functions.DBGDSCRext_read,
  ArmFull.Functions.DecodeSW,
  ArmFull.Functions.GetLoadStoreType,
  ArmFull.Functions.HaveDITExt,
  ArmFull.Functions.HaveFPAC,
  ArmFull.Functions.HaveFeatXS,
  ArmFull.Functions.HaveMTECanonicalTagCheckingExt,
  ArmFull.Functions.HaveQRDMLAHExt,
  ArmFull.Functions.HaveSMEF64F64,
  ArmFull.Functions.HaveStatisticalProfilingFDS,
  ArmFull.Functions.ICH_AP0R_SysRegWrite32_e8bf01c9f2e53161,
  ArmFull.Functions.MAP_vPARTID,
  ArmFull.Functions.MemCpyParametersIllformedE,
  ArmFull.Functions.RemapRegsHaveResetValues,
  ArmFull.Functions.SHA256hash,
  ArmFull.Functions.StandardFPSCRValue,
  ArmFull.Functions.VirtualFIQPending,
  ArmFull.Functions.__get_DBGOSDLR,
  ArmFull.Functions.get_R
]
