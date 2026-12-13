module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 59 functions at call-depth level 1, about 6 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_PARInnerAttrs,
  ArmFull.Functions.C47PickBPNOTIMPL,
  ArmFull.Functions.CCSIDR2_write,
  ArmFull.Functions.CNTHCTL_write,
  ArmFull.Functions.DFAR_NS_write,
  ArmFull.Functions.HDFAR_write,
  ArmFull.Functions.ID_MMFR2_write,
  ArmFull.Functions.ID_PFR0_write,
  ArmFull.Functions.PMINTENCLR_read,
  ArmFull.Functions.SETPreSizeChoice,
  ArmFull.Functions.VMPIDR_write,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_cfinv,
  ArmFull.Functions.undefined_MBReqTypes,
  ArmFull.Functions.undefined_TLBIOp,
  ArmFull.Functions.AArch32_CurrentCond,
  ArmFull.Functions.AMCFGR_write,
  ArmFull.Functions.C47PickSMD,
  ArmFull.Functions.CNTHPS_CTL_read,
  ArmFull.Functions.DBGDTRRXint_read,
  ArmFull.Functions.DBGWVR_read,
  ArmFull.Functions.ERRSELR_read,
  ArmFull.Functions.ICC_CTLR_NS_read,
  ArmFull.Functions.ICH_ELRSR_read,
  ArmFull.Functions.PMCEID2_write,
  ArmFull.Functions.REVIDR_read,
  ArmFull.Functions.SPESampleAddOpOther__1,
  ArmFull.Functions.__UNKNOWN_bit,
  ArmFull.Functions.undefined_CSSELR_Type,
  ArmFull.Functions.AArch64_S1EPD,
  ArmFull.Functions.CNTP_CTL_NS_write,
  ArmFull.Functions.DBGDTRTXext_read,
  ArmFull.Functions.DBGVCR_write,
  ArmFull.Functions.EDSCR2_write,
  ArmFull.Functions.ERXMISC0_write,
  ArmFull.Functions.ICC_HPPIR1_write,
  ArmFull.Functions.ICV_EOIR1_write,
  ArmFull.Functions.IsG1ActivityMonitorImplemented,
  ArmFull.Functions.MVFR2_write,
  ArmFull.Functions.RotCell,
  ArmFull.Functions.SPEAddByteToRecord,
  ArmFull.Functions.SetInGuardedPage,
  ArmFull.Functions.VPIDR_write,
  ArmFull.Functions.start_translation,
  ArmFull.Functions.undefined_CNTP_CTL_Type,
  ArmFull.Functions.undefined_MAIRType,
  ArmFull.Functions.undefined_PAR_Type,
  ArmFull.Functions.undefined_Shareability,
  ArmFull.Functions.undefined_TLBILevel,
  ArmFull.Functions.CNTHVS_CTL_read,
  ArmFull.Functions.DBGWCR_read,
  ArmFull.Functions.EDSCR_read,
  ArmFull.Functions.ERXADDR2_read,
  ArmFull.Functions.ICH_EISR_read,
  ArmFull.Functions.ICV_HPPIR0_read,
  ArmFull.Functions.IsG1ActivityMonitorOffsetImplemented,
  ArmFull.Functions.PC_read,
  ArmFull.Functions.SetBTypeCompatible,
  ArmFull.Functions.__ArmCertRequireVectorLength,
  ArmFull.Functions.undefined_Permissions
]
