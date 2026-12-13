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
  ArmFull.Functions.AArch64_S1OutputMECID,
  ArmFull.Functions.C47PickINSTRDEVICE,
  ArmFull.Functions.DBGBCR_set,
  ArmFull.Functions.ERXMISC7_write,
  ArmFull.Functions.HDFAR_write,
  ArmFull.Functions.ICC_PMR_write,
  ArmFull.Functions.ICV_IAR0_write,
  ArmFull.Functions.InitVariantImplemented,
  ArmFull.Functions.PMINTEN_read,
  ArmFull.Functions.__set_CNTHPS_CTL_EL2,
  ArmFull.Functions.undefined_MAIR0_Type,
  ArmFull.Functions.AESInvMixColumns,
  ArmFull.Functions.CCSIDR_read,
  ArmFull.Functions.DBGDTRRXint_read,
  ArmFull.Functions.HAIFSR_read,
  ArmFull.Functions.ICC_HPPIR1_read,
  ArmFull.Functions.ICV_IAR1_read,
  ArmFull.Functions.LS64InstructionSyndrome,
  ArmFull.Functions.PMUSERENR_write,
  ArmFull.Functions.TPIDRURO_NS_read,
  ArmFull.Functions.__set_MDSCR_EL1,
  ArmFull.Functions.undefined_MemTagType,
  ArmFull.Functions.AMCGCR_read,
  ArmFull.Functions.CNTHP_CVAL_write,
  ArmFull.Functions.DBGVCR_write,
  ArmFull.Functions.FPPointFive,
  ArmFull.Functions.ICC_ASGI1R_write,
  ArmFull.Functions.ICH_LRC_set,
  ArmFull.Functions.ICV_HPPIR1_write,
  ArmFull.Functions.IsG1ActivityMonitorImplemented,
  ArmFull.Functions.PMSWINC_read,
  ArmFull.Functions.Split,
  ArmFull.Functions.VPIDR_write,
  ArmFull.Functions.undefined_DSBAlias,
  ArmFull.Functions.undefined_TLBILevel,
  ArmFull.Functions.AArch32_MAIRAttr,
  ArmFull.Functions.BitReverse,
  ArmFull.Functions.ConditionHolds,
  ArmFull.Functions.ERXCTLR2_read,
  ArmFull.Functions.HCR_read,
  ArmFull.Functions.ICC_IGRPEN1_NS_read,
  ArmFull.Functions.ICV_IGRPEN0_read,
  ArmFull.Functions.IsDebugException,
  ArmFull.Functions.PMOVSR_write,
  ArmFull.Functions.TPIDRPRW_NS_read,
  ArmFull.Functions.__set_CNTV_CTL_EL0,
  ArmFull.Functions.undefined_MemAttrHints
]
