module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 46 functions at call-depth level 1, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AMCNTENSET0_read,
  ArmFull.Functions.CNTHP_CTL_write,
  ArmFull.Functions.DBGPRCR_write,
  ArmFull.Functions.ERXMISC3_write,
  ArmFull.Functions.HACTLR2_write,
  ArmFull.Functions.ICC_EOIR0_write,
  ArmFull.Functions.MVFR1_write,
  ArmFull.Functions.ResetSMEState,
  ArmFull.Functions.TTBCR2_NS_write,
  ArmFull.Functions.__CheckForEmulatorTermination,
  ArmFull.Functions.undefined_FPUnaryOp,
  ArmFull.Functions.undefined_VBitOp,
  ArmFull.Functions.C47PickSMD,
  ArmFull.Functions.DBGDCCINT_read,
  ArmFull.Functions.ERXSTATUS_read,
  ArmFull.Functions.HTCR_read,
  ArmFull.Functions.ICH_AP0R_read,
  ArmFull.Functions.ID_MMFR1_read,
  ArmFull.Functions.PMCEID0_write,
  ArmFull.Functions.SPESampleSIMDFPLoadStore,
  ArmFull.Functions.VTTBR_EL2_read,
  ArmFull.Functions.undefined_ErrorState,
  ArmFull.Functions.undefined_TMFailure,
  ArmFull.Functions.C47PickLS64UNSUPPORTED,
  ArmFull.Functions.DBGBVR_set,
  ArmFull.Functions.ERXMISC4_write,
  ArmFull.Functions.HRMR_write,
  ArmFull.Functions.ICC_SRE_S_write,
  ArmFull.Functions.ID_ISAR6_write,
  ArmFull.Functions.PMCCNTR_read,
  ArmFull.Functions.SPESampleExtendedLoadStore,
  ArmFull.Functions.mapvpmw,
  ArmFull.Functions.undefined_PSTATEField,
  ArmFull.Functions.AMCGCR_write,
  ArmFull.Functions.CNTHVS_CTL_read,
  ArmFull.Functions.DBGWCR_read,
  ArmFull.Functions.ExclusiveMonitorsStatus,
  ArmFull.Functions.HVBAR_read,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958,
  ArmFull.Functions.ICV_BPR0_read,
  ArmFull.Functions.ID_MMFR0_read,
  ArmFull.Functions.PMCCNTR_write,
  ArmFull.Functions.SPESampleGeneralPurposeLoadStore,
  ArmFull.Functions.__ArmCertRequireVectorLength,
  ArmFull.Functions.undefined_FPType,
  ArmFull.Functions.undefined_VARange
]
