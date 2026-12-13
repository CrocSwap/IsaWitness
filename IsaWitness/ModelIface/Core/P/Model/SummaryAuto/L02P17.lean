module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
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
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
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
  ArmFull.Functions.AArch32_EncodeAsyncErrorSyndrome,
  ArmFull.Functions.AArch32_ExceptionClass,
  ArmFull.Functions.ComputePACIMPDEF,
  ArmFull.Functions.ElemFFR_read,
  ArmFull.Functions.HaveEnhancedPAC,
  ArmFull.Functions.HaveFJCVTZSExt,
  ArmFull.Functions.HaveFeatEBEP,
  ArmFull.Functions.HaveMPAMv1p1Ext,
  ArmFull.Functions.HaveMTEExt,
  ArmFull.Functions.HaveSMEFullA64,
  ArmFull.Functions.HaveTME,
  ArmFull.Functions.ReportErrorAsUER,
  ArmFull.Functions.ReportedPARShareability,
  ArmFull.Functions.Restarting,
  ArmFull.Functions.Reverse,
  ArmFull.Functions.SPESampleAddOpOther,
  ArmFull.Functions.SetPSTATE_ZA,
  ArmFull.Functions.WaitForEventUntilDelay,
  ArmFull.Functions.__set_CNTHP_CTL,
  ArmFull.Functions.undefined_S2TTWParams,
  ArmFull.Functions.AArch64_S1POR,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_bbcf6bc1df66bebc,
  ArmFull.Functions.ChooseRandomNonExcludedTag,
  ArmFull.Functions.GCSPCRSelected,
  ArmFull.Functions.HaveFP16Ext,
  ArmFull.Functions.HaveFeatHPMN0,
  ArmFull.Functions.HavePACQARMA3Generic,
  ArmFull.Functions.HaveRASv2Ext,
  ArmFull.Functions.HaveUAOExt,
  ArmFull.Functions.MemCpyParametersIllformedE,
  ArmFull.Functions.ReportErrorAsUEU,
  ArmFull.Functions.SCTLR_read,
  ArmFull.Functions.S_read,
  ArmFull.Functions.Vpart_read,
  ArmFull.Functions.undefined_FullAddress
]
