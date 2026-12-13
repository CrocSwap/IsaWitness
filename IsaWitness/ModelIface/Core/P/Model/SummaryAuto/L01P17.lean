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
  ArmFull.Functions.AArch32_PARInnerAttrs,
  ArmFull.Functions.AllInAlignedQuantity,
  ArmFull.Functions.CPYPreSizeChoice,
  ArmFull.Functions.HCPTR_write,
  ArmFull.Functions.ICC_IAR1_write,
  ArmFull.Functions.ICV_BPR0_write,
  ArmFull.Functions.ID_MMFR4_write,
  ArmFull.Functions.PMCNTENCLR_read,
  ArmFull.Functions.TweakCellInvRot,
  ArmFull.Functions.undefined_AccessType,
  ArmFull.Functions.undefined_S1AccessControls,
  ArmFull.Functions.AMAIR0_NS_write,
  ArmFull.Functions.CNTHPS_CTL_read,
  ArmFull.Functions.DBGOSLSR_read,
  ArmFull.Functions.ERXADDR_read,
  ArmFull.Functions.HCR2_read,
  ArmFull.Functions.ICC_IGRPEN0_read,
  ArmFull.Functions.ICV_AP1R_read,
  ArmFull.Functions.IFAR_NS_read,
  ArmFull.Functions.PMEVCNTR_set,
  ArmFull.Functions.TTBCR_NS_read,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_xaflag,
  ArmFull.Functions.undefined_PRRR_Type,
  ArmFull.Functions.AArch64_S2StartLevel,
  ArmFull.Functions.C47PickShareability,
  ArmFull.Functions.DBGDCCINT_write,
  ArmFull.Functions.ELR_hyp_write,
  ArmFull.Functions.HAIFSR_write,
  ArmFull.Functions.ICC_HPPIR1_write,
  ArmFull.Functions.ICV_IGRPEN1_write,
  ArmFull.Functions.MAIR1_S_write,
  ArmFull.Functions.PredCountTest,
  ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field,
  ArmFull.Functions.undefined_ICC_SRE_Type,
  ArmFull.Functions.BTypeCompatible_BTI,
  ArmFull.Functions.CSSELR_NS_write,
  ArmFull.Functions.EDECCR_read,
  ArmFull.Functions.HACTLR2_read,
  ArmFull.Functions.ICC_EOIR0_read,
  ArmFull.Functions.ICV_HPPIR0_read,
  ArmFull.Functions.ID_PFR0_read,
  ArmFull.Functions.PMCNTENSET_write,
  ArmFull.Functions.SPSR_svc_write,
  ArmFull.Functions.SignedSatQ,
  ArmFull.Functions.__set_CNTHV_CTL_EL2,
  ArmFull.Functions.undefined_MBReqDomain
]
