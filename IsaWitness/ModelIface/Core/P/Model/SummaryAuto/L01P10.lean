module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 56 functions at call-depth level 1, about 6 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AMAIR0_NS_read,
  ArmFull.Functions.C47PickWBOVERLAPLD,
  ArmFull.Functions.DBGDTRTXint_write,
  ArmFull.Functions.DBGWCR_set,
  ArmFull.Functions.DSPSR2_write,
  ArmFull.Functions.HACTLR2_write,
  ArmFull.Functions.ICC_AP0R_set,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639,
  ArmFull.Functions.ICV_PMR_write,
  ArmFull.Functions.PMCCFILTR_read,
  ArmFull.Functions.PMCNTENCLR_read,
  ArmFull.Functions.ResetSMEState,
  ArmFull.Functions.TTBCR2_NS_write,
  ArmFull.Functions.AMCNTENCLR0_write,
  ArmFull.Functions.ERXMISC0_read,
  ArmFull.Functions.ERXMISC6_read,
  ArmFull.Functions.FPOnePointFive,
  ArmFull.Functions.HasArchVersion,
  ArmFull.Functions.ICH_VTR_read,
  ArmFull.Functions.ICV_RPR_read,
  ArmFull.Functions.ID_MMFR3_read,
  ArmFull.Functions.IPAValid,
  ArmFull.Functions.RecipEstimate,
  ArmFull.Functions.SPSR_hyp_write,
  ArmFull.Functions.SpeculativeStoreBypassBarrierToVA,
  ArmFull.Functions.ZT0_set,
  ArmFull.Functions.undefined_Fault,
  ArmFull.Functions.undefined_GPTTable,
  ArmFull.Functions.undefined_MOPSStage,
  ArmFull.Functions.undefined_PrivilegeLevel,
  ArmFull.Functions.undefined_TGx,
  ArmFull.Functions.AArch64_ImpDefSysRegRead128,
  ArmFull.Functions.CNTV_CVAL_write,
  ArmFull.Functions.ERXADDR_write,
  ArmFull.Functions.ERXMISC4_write,
  ArmFull.Functions.ERXMISC6_write,
  ArmFull.Functions.HACTLR_write,
  ArmFull.Functions.ICH_MISR_write,
  ArmFull.Functions.ID_ISAR2_write,
  ArmFull.Functions.PMCR_read,
  ArmFull.Functions.Unreachable,
  ArmFull.Functions.undefined_Exception,
  ArmFull.Functions.AMCNTENCLR1_write,
  ArmFull.Functions.BitReverse,
  ArmFull.Functions.C47PickVMSR,
  ArmFull.Functions.CNTP_CVAL_NS_read,
  ArmFull.Functions.DBGBCR_read,
  ArmFull.Functions.ERXMISC7_read,
  ArmFull.Functions.HSTR_read,
  ArmFull.Functions.ICC_CTLR_S_read,
  ArmFull.Functions.ICC_IGRPEN1_NS_read,
  ArmFull.Functions.ICC_SRE_NS_read,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0,
  ArmFull.Functions.IFSR_NS_read,
  ArmFull.Functions.PMOVSR_write,
  ArmFull.Functions.undefined_ICC_IGRPEN1_EL1_Type
]
