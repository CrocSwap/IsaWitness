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
  ArmFull.Functions.AArch64_ImpDefSysRegWrite128,
  ArmFull.Functions.BranchRawCycleCount,
  ArmFull.Functions.ConstrainUnpredictableBool,
  ArmFull.Functions.EDECCR_write,
  ArmFull.Functions.Elem_set,
  ArmFull.Functions.HTPIDR_write,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegRead_6e9c00e7ee655a1c,
  ArmFull.Functions.ICV_EOIR0_write,
  ArmFull.Functions.ID_PFR2_write,
  ArmFull.Functions.PMEVCNTR_read,
  ArmFull.Functions.__UNKNOWN_integer,
  ArmFull.Functions.undefined_ICC_IGRPEN1_Type,
  ArmFull.Functions.AArch64_S2OutputMECID,
  ArmFull.Functions.AMUSERENR_read,
  ArmFull.Functions.CPACR_read__1,
  ArmFull.Functions.HACR_read,
  ArmFull.Functions.ICC_DIR_read,
  ArmFull.Functions.ICV_EOIR1_read,
  ArmFull.Functions.IsExclusiveGlobal,
  ArmFull.Functions.PMOVSSET_write,
  ArmFull.Functions.SetCurrentGCSPointer,
  ArmFull.Functions.__set_CNTHP_CTL_EL2,
  ArmFull.Functions.undefined_MAIR1_Type,
  ArmFull.Functions.AArch64_ImpDefSysRegRead128,
  ArmFull.Functions.AIFSR_NS_read,
  ArmFull.Functions.CNTFRQ_write,
  ArmFull.Functions.DBGOSDLR_write,
  ArmFull.Functions.FPConvertNaN,
  ArmFull.Functions.Hint_Branch,
  ArmFull.Functions.ICH_AP1R_set,
  ArmFull.Functions.ICV_DIR_write,
  ArmFull.Functions.IsAsyncAbort,
  ArmFull.Functions.PMOVSR_read,
  ArmFull.Functions.SendEventLocal,
  ArmFull.Functions.VDFSR_read,
  ArmFull.Functions.undefined_CacheOp,
  ArmFull.Functions.undefined_SCTLR_Type,
  ArmFull.Functions.AMEVCNTR0_EL0_set,
  ArmFull.Functions.CNTV_CTL_read,
  ArmFull.Functions.DSPSR2_read,
  ArmFull.Functions.ERRIDR_read,
  ArmFull.Functions.HAMAIR0_read,
  ArmFull.Functions.ICC_HSRE_read,
  ArmFull.Functions.IFSR_NS_read,
  ArmFull.Functions.PMEVTYPER_set,
  ArmFull.Functions.__UNKNOWN_boolean,
  ArmFull.Functions.undefined_ICC_IGRPEN1_EL1_Type
]
