module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18

/-! SummaryAuto summaries: 32 functions at call-depth level 2, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_7037d0a12cbf01ad,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b,
  ArmFull.Functions.FAR_set,
  ArmFull.Functions.FPDecodeRounding,
  ArmFull.Functions.HaveAArch32BF16Ext,
  ArmFull.Functions.HaveCNTSCExt,
  ArmFull.Functions.HaveExtendedECDebugEvents,
  ArmFull.Functions.HaveFP16MulNoRoundingToFP32Ext,
  ArmFull.Functions.HaveFeatHCX,
  ArmFull.Functions.HaveMTEStoreOnlyExt,
  ArmFull.Functions.HavePACIMPAuth,
  ArmFull.Functions.HaveSVE2,
  ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt,
  ArmFull.Functions.StateIsRecoverable,
  ArmFull.Functions.__set_PMCR,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_0efd385ac3f50aa7,
  ArmFull.Functions.D_read,
  ArmFull.Functions.ELR_read,
  ArmFull.Functions.FilterBranchRecord,
  ArmFull.Functions.GetAccumulatedFPExceptions,
  ArmFull.Functions.Halted,
  ArmFull.Functions.Have56BitPAExt,
  ArmFull.Functions.HaveDoubleLock,
  ArmFull.Functions.HaveFeatCMOW,
  ArmFull.Functions.HaveFeatLS64_ACCDATA,
  ArmFull.Functions.HavePACQARMA5Generic,
  ArmFull.Functions.HaveS1PIExt,
  ArmFull.Functions.ICH_AP1R_SysRegRead32_19b0a11aa0aeb1f4,
  ArmFull.Functions.IsASEInstruction,
  ArmFull.Functions.SoftwareStep_DidNotStep,
  ArmFull.Functions.__IMPDEF_bit,
  ArmFull.Functions.__UNKNOWN_GPTTable
]
