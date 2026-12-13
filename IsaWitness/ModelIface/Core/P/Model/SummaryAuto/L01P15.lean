module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 47 functions at call-depth level 1, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_S1DCacheEnabled,
  ArmFull.Functions.C47PickBPNOTIMPL,
  ArmFull.Functions.DACR_NS_write,
  ArmFull.Functions.EDSCR_write,
  ArmFull.Functions.Extend,
  ArmFull.Functions.HVBAR_write,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_b4a60e153456008a,
  ArmFull.Functions.ICV_HPPIR0_write,
  ArmFull.Functions.IFSR_NS_write,
  ArmFull.Functions.PMINTENCLR_read,
  ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field,
  ArmFull.Functions.undefined_ImmediateOp,
  ArmFull.Functions.ACTLR_NS_read,
  ArmFull.Functions.BFInfinity,
  ArmFull.Functions.CPYSizeChoice,
  ArmFull.Functions.HACTLR_read,
  ArmFull.Functions.ICC_EOIR1_read,
  ArmFull.Functions.ICV_HPPIR1_read,
  ArmFull.Functions.IsFeatureImplemented,
  ArmFull.Functions.PMSELR_write,
  ArmFull.Functions.SpeculativeStoreBypassBarrierToVA,
  ArmFull.Functions.__set_CNTP_CTL_EL0,
  ArmFull.Functions.undefined_MOPSStage,
  ArmFull.Functions.AArch64_ReportTagCheckFault,
  ArmFull.Functions.AMAIR1_NS_read,
  ArmFull.Functions.CNTHPS_CTL_write,
  ArmFull.Functions.DBGOSLSR_write,
  ArmFull.Functions.FPInfinity,
  ArmFull.Functions.ICC_AP1R_NS_set,
  ArmFull.Functions.ICH_ELRSR_write,
  ArmFull.Functions.ICV_EOIR1_write,
  ArmFull.Functions.IsExclusiveLocal,
  ArmFull.Functions.PMOVS_read,
  ArmFull.Functions.SetInGuardedPage,
  ArmFull.Functions.VFPExpandImm,
  ArmFull.Functions.undefined_CompareOp,
  ArmFull.Functions.undefined_Shareability,
  ArmFull.Functions.AMEVTYPER1_read,
  ArmFull.Functions.CONTEXTIDR_NS_read,
  ArmFull.Functions.DataMemoryBarrier,
  ArmFull.Functions.ERXADDR2_read,
  ArmFull.Functions.HCPTR_read,
  ArmFull.Functions.ICC_IAR1_read,
  ArmFull.Functions.ISR_write,
  ArmFull.Functions.PMINTENSET_write,
  ArmFull.Functions.__get_selected_SPMACCESSR_EL2_field,
  ArmFull.Functions.undefined_IFSR_Type
]
