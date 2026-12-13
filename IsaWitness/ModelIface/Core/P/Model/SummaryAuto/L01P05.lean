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
  ArmFull.Functions.AArch64_ImpDefSysInstr128,
  ArmFull.Functions.BitDeposit,
  ArmFull.Functions.CTR_read,
  ArmFull.Functions.HCR_write,
  ArmFull.Functions.ICC_IGRPEN1_NS_write,
  ArmFull.Functions.ICV_CTLR_write,
  ArmFull.Functions.ID_PFR0_write,
  ArmFull.Functions.PMCNTEN_read,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_cfinv,
  ArmFull.Functions.undefined_PGSe,
  ArmFull.Functions.AArch32_CurrentCond,
  ArmFull.Functions.AMCFGR_write,
  ArmFull.Functions.CNTHP_CVAL_read,
  ArmFull.Functions.DBGVCR_read,
  ArmFull.Functions.ExternalInvasiveDebugEnabled,
  ArmFull.Functions.HasArchVersion,
  ArmFull.Functions.ICH_AP1R_read,
  ArmFull.Functions.ICV_DIR_read,
  ArmFull.Functions.InstructionSynchronizationBarrier,
  ArmFull.Functions.PMINTEN_write,
  ArmFull.Functions.__DefaultCond,
  ArmFull.Functions.undefined_Fault,
  ArmFull.Functions.undefined___InstrEnc,
  ArmFull.Functions.AMEVTYPER0_read,
  ArmFull.Functions.CNTV_CVAL_write,
  ArmFull.Functions.DSPSR_write,
  ArmFull.Functions.Din_read,
  ArmFull.Functions.ERXSTATUS_write,
  ArmFull.Functions.HTCR_write,
  ArmFull.Functions.ICH_AP0R_set,
  ArmFull.Functions.ID_MMFR3_write,
  ArmFull.Functions.PMCEID3_read,
  ArmFull.Functions.ThisInstrLength,
  ArmFull.Functions.__SetThisInstrDetails,
  ArmFull.Functions.undefined_ICC_AP1R_EL1_Type,
  ArmFull.Functions.AArch64_S1ICacheEnabled,
  ArmFull.Functions.C47PickRESWPMASK,
  ArmFull.Functions.DBGCLAIMSET_read,
  ArmFull.Functions.EDSCR_read,
  ArmFull.Functions.HADFSR_read,
  ArmFull.Functions.ICC_HPPIR0_read,
  ArmFull.Functions.ICV_IAR0_read,
  ArmFull.Functions.ID_PFR2_read,
  ArmFull.Functions.PMCR_write,
  ArmFull.Functions.ThrowSError,
  ArmFull.Functions.take_exception,
  ArmFull.Functions.undefined_RestrictType
]
