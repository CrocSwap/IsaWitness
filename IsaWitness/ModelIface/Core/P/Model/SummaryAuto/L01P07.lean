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
  ArmFull.Functions.ADFSR_NS_write,
  ArmFull.Functions.C47PickS2RESMEMATTR,
  ArmFull.Functions.DBGCLAIMSET_write,
  ArmFull.Functions.ERXADDR2_write,
  ArmFull.Functions.FPOne,
  ArmFull.Functions.ICC_AP1R_S_set,
  ArmFull.Functions.ICH_HCR_write,
  ArmFull.Functions.ICV_PMR_write,
  ArmFull.Functions.IsExternalSyncAbort,
  ArmFull.Functions.PMSELR_read,
  ArmFull.Functions.SetBTypeNext,
  ArmFull.Functions.VDISR_read,
  ArmFull.Functions.undefined_CachePASpace,
  ArmFull.Functions.undefined_SRType,
  ArmFull.Functions.C47PickALUEXCEPTIONRETURN,
  ArmFull.Functions.ConsumptionOfSpeculativeDataBarrier,
  ArmFull.Functions.ERXMISC0_read,
  ArmFull.Functions.HIFAR_read,
  ArmFull.Functions.ICC_RPR_read,
  ArmFull.Functions.ICV_RPR_read,
  ArmFull.Functions.MPAM3_EL3_read,
  ArmFull.Functions.REVIDR_read,
  ArmFull.Functions.TweakCellRot,
  ArmFull.Functions.undefined_BranchType,
  ArmFull.Functions.undefined_S1PIRType,
  ArmFull.Functions.BFZero,
  ArmFull.Functions.CSSELR_NS_read,
  ArmFull.Functions.ERXADDR_write,
  ArmFull.Functions.HCR2_write,
  ArmFull.Functions.ICC_IGRPEN0_write,
  ArmFull.Functions.ID_DFR0_write,
  ArmFull.Functions.MVFR0_write,
  ArmFull.Functions.RecipSqrtEstimate,
  ArmFull.Functions.__set_CNTHVS_CTL_EL2,
  ArmFull.Functions.undefined_MAIRType,
  ArmFull.Functions.ADFSR_NS_read,
  ArmFull.Functions.CCSIDR2_read,
  ArmFull.Functions.DBGDTRRXext_read,
  ArmFull.Functions.ERXMISC1_read,
  ArmFull.Functions.HMAIR0_read,
  ArmFull.Functions.ICC_SGI0R_read,
  ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented,
  ArmFull.Functions.PMSWINC_write,
  ArmFull.Functions.VDFSR_write,
  ArmFull.Functions.undefined_CacheOpScope,
  ArmFull.Functions.undefined_SDFType
]
