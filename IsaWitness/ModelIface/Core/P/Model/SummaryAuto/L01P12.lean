module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 57 functions at call-depth level 1, about 6 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_S1DCacheEnabled,
  ArmFull.Functions.AMCNTENSET0_read,
  ArmFull.Functions.AMEVTYPER1_set,
  ArmFull.Functions.BranchRawCycleCount,
  ArmFull.Functions.C47PickINSTRDEVICE,
  ArmFull.Functions.ERXMISC7_write,
  ArmFull.Functions.FPOne,
  ArmFull.Functions.FPZero,
  ArmFull.Functions.HAMAIR0_write,
  ArmFull.Functions.ICC_HPPIR0_write,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a,
  ArmFull.Functions.IsExternalSyncAbort,
  ArmFull.Functions.TPIDRURW_NS_write,
  ArmFull.Functions.end_translation,
  ArmFull.Functions.undefined_CONTEXTIDR_Type,
  ArmFull.Functions.AArch64_S2OutputMECID,
  ArmFull.Functions.AMUSERENR_read,
  ArmFull.Functions.C47PickALUEXCEPTIONRETURN,
  ArmFull.Functions.DLR_read,
  ArmFull.Functions.FirstBranchAfterProhibited,
  ArmFull.Functions.HAIFSR_read,
  ArmFull.Functions.ICC_IAR0_read,
  ArmFull.Functions.ICH_MISR_read,
  ArmFull.Functions.ICV_AP1R_read,
  ArmFull.Functions.PMCCFILTR_write,
  ArmFull.Functions.PMCNTENCLR_write,
  ArmFull.Functions.SETSizeChoice,
  ArmFull.Functions.TweakCellRot,
  ArmFull.Functions.VPIDR_read,
  ArmFull.Functions.undefined_S1PIRType,
  ArmFull.Functions.AMCNTENSET1_read,
  ArmFull.Functions.CNTHP_CVAL_write,
  ArmFull.Functions.CPACR_write,
  ArmFull.Functions.HTCR_write,
  ArmFull.Functions.HTRFCR_write,
  ArmFull.Functions.Hint_Branch,
  ArmFull.Functions.ICC_BPR1_NS_write,
  ArmFull.Functions.ICH_ELRSR_write,
  ArmFull.Functions.ICV_IAR1_write,
  ArmFull.Functions.IFAR_NS_write,
  ArmFull.Functions.SPSR_svc_read,
  ArmFull.Functions.VTTBR_EL2_write,
  ArmFull.Functions.undefined_CacheOp,
  ArmFull.Functions.undefined_CompareOp,
  ArmFull.Functions.undefined_DSBAlias,
  ArmFull.Functions.undefined_InterruptReq,
  ArmFull.Functions.undefined_MemType,
  ArmFull.Functions.AMCNTENSET1_write,
  ArmFull.Functions.ERXCTLR2_read,
  ArmFull.Functions.HPFAR_read,
  ArmFull.Functions.HVBAR_read,
  ArmFull.Functions.ICC_AP1R_S_read,
  ArmFull.Functions.ID_DFR1_read,
  ArmFull.Functions.ISR_write,
  ArmFull.Functions.MAIR0_S_read,
  ArmFull.Functions.PMCEID1_write,
  ArmFull.Functions.__set_CNTHV_CTL_EL2
]
