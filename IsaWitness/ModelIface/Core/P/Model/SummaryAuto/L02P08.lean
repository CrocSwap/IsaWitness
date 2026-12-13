module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21

/-! SummaryAuto summaries: 32 functions at call-depth level 2, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_EncodeAsyncErrorSyndrome,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_32a7e4332477435d,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9b9b8289286b389f,
  ArmFull.Functions.AddressSupportsLS64,
  ArmFull.Functions.ConstrainUnpredictable,
  ArmFull.Functions.HaveDoPD,
  ArmFull.Functions.HaveECVExt,
  ArmFull.Functions.HaveFPACCombined,
  ArmFull.Functions.HaveMTEAsyncExt,
  ArmFull.Functions.HaveSMEF16F16,
  ArmFull.Functions.HaveSysReg128,
  ArmFull.Functions.MemSetZeroSizeCheck,
  ArmFull.Functions.ReportErrorAsUncategorized,
  ArmFull.Functions.SoftwareStep_SteppedEX,
  ArmFull.Functions.__UNKNOWN_GPTEntry,
  ArmFull.Functions.__set_PMCR_EL0,
  ArmFull.Functions.AArch64_HaveHPDExt,
  ArmFull.Functions.AArch64_S2InconsistentSL,
  ArmFull.Functions.AArch64_SettingDirtyStatePermitted,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_906fb8ee06808f75,
  ArmFull.Functions.DFAR_S_write,
  ArmFull.Functions.ESR_set,
  ArmFull.Functions.FPDecodeRM,
  ArmFull.Functions.HaveEnhancedPAC2,
  ArmFull.Functions.HaveFeatABLE,
  ArmFull.Functions.HavePACIMPGeneric,
  ArmFull.Functions.HavePMUv3TH,
  ArmFull.Functions.HaveStatisticalProfilingFDS,
  ArmFull.Functions.HaveTWEDExt,
  ArmFull.Functions.MemSetParametersIllformedM,
  ArmFull.Functions.NextInstrAddr,
  ArmFull.Functions.set_R_bits
]
