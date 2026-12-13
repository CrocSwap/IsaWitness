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
  ArmFull.Functions.AMEVTYPER1_set,
  ArmFull.Functions.CNTV_CTL_write,
  ArmFull.Functions.DSPSR2_write,
  ArmFull.Functions.HSTR_write,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_ed1ffcaf90ab8639,
  ArmFull.Functions.ID_ISAR5_write,
  ArmFull.Functions.PMCCFILTR_read,
  ArmFull.Functions.SPEEmptyRecord,
  ArmFull.Functions.__UNKNOWN_PMGtype,
  ArmFull.Functions.undefined_ICC_BPR1_Type,
  ArmFull.Functions.AArch64_S1DisabledOutputMECID,
  ArmFull.Functions.AMEVCNTR1_set,
  ArmFull.Functions.CNTV_CVAL_read,
  ArmFull.Functions.DSPSR_read,
  ArmFull.Functions.FirstBranchAfterProhibited,
  ArmFull.Functions.ICC_CTLR_NS_read,
  ArmFull.Functions.ICH_MISR_read,
  ArmFull.Functions.ICV_BPR1_read,
  ArmFull.Functions.IPAValid,
  ArmFull.Functions.PMINTENCLR_write,
  ArmFull.Functions.SP_set,
  ArmFull.Functions.__set_BRBINFINJ_EL1,
  ArmFull.Functions.undefined_InstrSet,
  ArmFull.Functions.AArch64_ChooseNonExcludedTag,
  ArmFull.Functions.AESInvSubBytes,
  ArmFull.Functions.CCSIDR_write,
  ArmFull.Functions.DBGDTRTXext_read,
  ArmFull.Functions.EndOfInstruction,
  ArmFull.Functions.HTRFCR_write,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_20248cc458e10785,
  ArmFull.Functions.ICV_BPR1_write,
  ArmFull.Functions.ISR_read,
  ArmFull.Functions.PMINTENSET_read,
  ArmFull.Functions.SPSR_svc_read,
  ArmFull.Functions.Unreachable,
  ArmFull.Functions.undefined_CNTP_CTL_Type,
  ArmFull.Functions.undefined_S1PORType,
  ArmFull.Functions.AMCNTENSET1_write,
  ArmFull.Functions.CNTP_CVAL_NS_read,
  ArmFull.Functions.DISR_read,
  ArmFull.Functions.FPTwo,
  ArmFull.Functions.ICC_BPR1_S_read,
  ArmFull.Functions.ID_ISAR1_read,
  ArmFull.Functions.MaxImplementedSVL,
  ArmFull.Functions.SCTLR_NS_read,
  ArmFull.Functions.__UNKNOWN_PARTIDtype,
  ArmFull.Functions.undefined_ICC_BPR1_EL1_Type
]
