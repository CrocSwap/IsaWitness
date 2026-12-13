module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 52 functions at call-depth level 1, about 6 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ImpDefSysRegWrite128,
  ArmFull.Functions.AMCR_read,
  ArmFull.Functions.DACR_NS_write,
  ArmFull.Functions.ERXMISC3_write,
  ArmFull.Functions.ICV_CTLR_write,
  ArmFull.Functions.ICV_IAR0_write,
  ArmFull.Functions.IFSR_NS_write,
  ArmFull.Functions.MVFR1_write,
  ArmFull.Functions.__UNKNOWN_integer,
  ArmFull.Functions.undefined_DACR_Type,
  ArmFull.Functions.AMCNTENSET0_write,
  ArmFull.Functions.CPACR_read__1,
  ArmFull.Functions.ERXADDR_read,
  ArmFull.Functions.HTCR_read,
  ArmFull.Functions.ICH_AP0R_read,
  ArmFull.Functions.ICH_AP1R_read,
  ArmFull.Functions.ICV_IAR1_read,
  ArmFull.Functions.ID_ISAR2_read,
  ArmFull.Functions.PMINTEN_write,
  ArmFull.Functions.SetCurrentGCSPointer,
  ArmFull.Functions.undefined_DFSR_Type,
  ArmFull.Functions.undefined_ErrorState,
  ArmFull.Functions.C47PickLS64UNSUPPORTED,
  ArmFull.Functions.C47PickShareability,
  ArmFull.Functions.DBGBVR_set,
  ArmFull.Functions.DBGDCCINT_write,
  ArmFull.Functions.DBGOSLSR_write,
  ArmFull.Functions.ERRSELR_write,
  ArmFull.Functions.HDCR_write,
  ArmFull.Functions.ICH_LRC_set,
  ArmFull.Functions.ID_DFR0_write,
  ArmFull.Functions.LastInITBlock,
  ArmFull.Functions.PMCCNTR_read,
  ArmFull.Functions.PMSWINC_read,
  ArmFull.Functions.RecipSqrtEstimate,
  ArmFull.Functions.TTBCR_NS_write,
  ArmFull.Functions.AMCGCR_write,
  ArmFull.Functions.AMEVTYPER1_read,
  ArmFull.Functions.CONTEXTIDR_NS_read,
  ArmFull.Functions.ERXMISC5_read,
  ArmFull.Functions.ICC_BPR1_S_read,
  ArmFull.Functions.ICC_PMR_read,
  ArmFull.Functions.ID_MMFR0_read,
  ArmFull.Functions.ID_MMFR4_read,
  ArmFull.Functions.PACCellShuffle,
  ArmFull.Functions.SPSR_svc_write,
  ArmFull.Functions.UnsignedSatQ,
  ArmFull.Functions.VMPIDR_read,
  ArmFull.Functions.__UNKNOWN_PARTIDtype,
  ArmFull.Functions.undefined_ICC_BPR1_EL1_Type,
  ArmFull.Functions.undefined_RestrictType,
  ArmFull.Functions.undefined_VARange
]
