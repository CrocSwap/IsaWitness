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
  ArmFull.Functions.ADFSR_NS_write,
  ArmFull.Functions.AllInAlignedQuantity,
  ArmFull.Functions.CTR_read,
  ArmFull.Functions.ERXCTLR2_write,
  ArmFull.Functions.ERXFR_read,
  ArmFull.Functions.GetCurrentGCSPointer,
  ArmFull.Functions.HADFSR_write,
  ArmFull.Functions.HCPTR_write,
  ArmFull.Functions.HVBAR_write,
  ArmFull.Functions.ID_AFR0_write,
  ArmFull.Functions.ID_ISAR5_write,
  ArmFull.Functions.TPIDRPRW_NS_write,
  ArmFull.Functions.TTBR0_EL2_write,
  ArmFull.Functions.__set_CNTPS_CTL_EL1,
  ArmFull.Functions.undefined_MAIR0_Type,
  ArmFull.Functions.undefined_NMRR_Type,
  ArmFull.Functions.AArch32_VAIsOutOfRange,
  ArmFull.Functions.C47PickRESBPMASK,
  ArmFull.Functions.CCSIDR_read,
  ArmFull.Functions.CNTHV_CTL_read,
  ArmFull.Functions.DBGCLAIMCLR_read,
  ArmFull.Functions.HRMR_read,
  ArmFull.Functions.ICC_RPR_read,
  ArmFull.Functions.MAIR1_S_read,
  ArmFull.Functions.MVFR0_read,
  ArmFull.Functions.PACSub,
  ArmFull.Functions.__set_CNTHP_CTL_EL2,
  ArmFull.Functions.__set_CNTP_CTL_EL0,
  ArmFull.Functions.undefined_BranchType,
  ArmFull.Functions.undefined_MAIR1_Type,
  ArmFull.Functions.AArch64_ChooseNonExcludedTag,
  ArmFull.Functions.AMEVCNTR0_EL0_read,
  ArmFull.Functions.AMEVTYPER0_read,
  ArmFull.Functions.ERXCTLR_write,
  ArmFull.Functions.EndOfInstruction,
  ArmFull.Functions.ICC_ASGI1R_write,
  ArmFull.Functions.ICH_AP0R_set,
  ArmFull.Functions.ICV_DIR_write,
  ArmFull.Functions.MAIR1_S_write,
  ArmFull.Functions.ROL,
  ArmFull.Functions.VDFSR_read,
  ArmFull.Functions.ZeroUnsignedSatQ,
  ArmFull.Functions.__UNKNOWN_bits,
  ArmFull.Functions.AESMixColumns,
  ArmFull.Functions.DBGPRCR_read,
  ArmFull.Functions.DISR_read,
  ArmFull.Functions.GetCacheInfo,
  ArmFull.Functions.ICC_HSRE_read,
  ArmFull.Functions.ICV_AP0R_read,
  ArmFull.Functions.MPIDR_read,
  ArmFull.Functions.PMCCNTR_write,
  ArmFull.Functions.SPEBufferIsFull,
  ArmFull.Functions.ThrowSError,
  ArmFull.Functions.V_read,
  ArmFull.Functions.undefined_Constraint,
  ArmFull.Functions.undefined_FPType,
  ArmFull.Functions.undefined_MBReqDomain
]
