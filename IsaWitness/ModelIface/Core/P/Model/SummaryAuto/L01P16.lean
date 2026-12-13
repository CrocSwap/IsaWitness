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
  ArmFull.Functions.CONTEXTIDR_NS_write,
  ArmFull.Functions.DataSynchronizationBarrier,
  ArmFull.Functions.HAMAIR0_write,
  ArmFull.Functions.ICC_HSRE_write,
  ArmFull.Functions.ICV_AP0R_set,
  ArmFull.Functions.ID_MMFR2_write,
  ArmFull.Functions.PMCEID2_read,
  ArmFull.Functions.SPSR_hyp_read,
  ArmFull.Functions.TTBR0_EL2_write,
  ArmFull.Functions.report_tlbi,
  ArmFull.Functions.undefined_PrefetchHint,
  ArmFull.Functions.AIDR_read,
  ArmFull.Functions.CNTFRQ_read,
  ArmFull.Functions.DBGOSDLR_read,
  ArmFull.Functions.ERRSELR_read,
  ArmFull.Functions.HAMAIR1_read,
  ArmFull.Functions.ICC_IAR0_read,
  ArmFull.Functions.ICH_VTR_read,
  ArmFull.Functions.ID_ISAR0_read,
  ArmFull.Functions.MVFR2_read,
  ArmFull.Functions.ResetSVEState,
  ArmFull.Functions.TRFCR_read,
  ArmFull.Functions.execute_aarch32_instrs_SETPAN_Op_A_txt,
  ArmFull.Functions.undefined_PARTIDspaceType,
  ArmFull.Functions.AArch64_S1EPD,
  ArmFull.Functions.C47PickRESTnSZ,
  ArmFull.Functions.DBGCLAIMCLR_write,
  ArmFull.Functions.EDSCR2_write,
  ArmFull.Functions.HACTLR_write,
  ArmFull.Functions.ICC_EOIR1_write,
  ArmFull.Functions.ICV_IAR1_write,
  ArmFull.Functions.LastInITBlock,
  ArmFull.Functions.PRRR_NS_read,
  ArmFull.Functions.__UNKNOWN_bits,
  ArmFull.Functions.undefined_ICC_CTLR_Type,
  ArmFull.Functions.ActivePredicateElement,
  ArmFull.Functions.CPYPostSizeChoice,
  ArmFull.Functions.GetCacheInfo,
  ArmFull.Functions.ICC_CTLR_S_read,
  ArmFull.Functions.ICV_EOIR0_read,
  ArmFull.Functions.ID_MMFR4_read,
  ArmFull.Functions.PMCEID3_write,
  ArmFull.Functions.SPEStopCounter,
  ArmFull.Functions.SetBTypeCompatible,
  ArmFull.Functions.__set_BRBTGTINJ_EL1,
  ArmFull.Functions.undefined_LogicalOp
]
