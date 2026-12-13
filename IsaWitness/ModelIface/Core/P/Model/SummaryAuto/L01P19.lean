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
  ArmFull.Functions.CNTHP_CTL_write,
  ArmFull.Functions.DBGDTRRXext_write,
  ArmFull.Functions.DataSynchronizationBarrier,
  ArmFull.Functions.HPFAR_write,
  ArmFull.Functions.ICC_BPR0_write,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_59f0de8946000971,
  ArmFull.Functions.PMEVCNTR_read,
  ArmFull.Functions.PMSELR_read,
  ArmFull.Functions.__set_CNTHPS_CTL_EL2,
  ArmFull.Functions.undefined_ICC_IGRPEN1_Type,
  ArmFull.Functions.undefined_ImmediateOp,
  ArmFull.Functions.AMCR_write,
  ArmFull.Functions.CNTP_CTL_NS_read,
  ArmFull.Functions.DFSR_NS_read,
  ArmFull.Functions.ERXCTLR_read,
  ArmFull.Functions.ICC_EOIR1_read,
  ArmFull.Functions.ICV_EOIR1_read,
  ArmFull.Functions.PMINTENCLR_write,
  ArmFull.Functions.SP_set,
  ArmFull.Functions.TPIDRURO_NS_read,
  ArmFull.Functions.ThisInstr,
  ArmFull.Functions.VDISR_write,
  ArmFull.Functions.undefined_ICC_SRE_EL1_Type,
  ArmFull.Functions.undefined_PARTIDspaceType,
  ArmFull.Functions.AArch32_ITAdvance,
  ArmFull.Functions.AESInvSubBytes,
  ArmFull.Functions.BFZero,
  ArmFull.Functions.CNTVOFF_write,
  ArmFull.Functions.ICC_IAR0_write,
  ArmFull.Functions.ICC_RPR_write,
  ArmFull.Functions.ICH_AP1R_set,
  ArmFull.Functions.ICV_BPR1_write,
  ArmFull.Functions.ID_ISAR4_write,
  ArmFull.Functions.ID_MMFR3_write,
  ArmFull.Functions.ISR_read,
  ArmFull.Functions.PMCNTENSET_read,
  ArmFull.Functions.SDER32_EL3_write,
  ArmFull.Functions.undefined_ICC_AP1R_EL1_Type,
  ArmFull.Functions.undefined_Regime,
  ArmFull.Functions.undefined_TimeStamp,
  ArmFull.Functions.AArch64_S1AMECFault,
  ArmFull.Functions.ActivePredicateElement,
  ArmFull.Functions.C47PickRESWPMASK,
  ArmFull.Functions.CNTKCTL_read__1,
  ArmFull.Functions.CNTV_CTL_read,
  ArmFull.Functions.DBGDTRTXext_write,
  ArmFull.Functions.ERXFR2_read,
  ArmFull.Functions.FPMaxNormal,
  ArmFull.Functions.HAMAIR0_read,
  ArmFull.Functions.ICH_HCR_read,
  ArmFull.Functions.ICV_IAR0_read,
  ArmFull.Functions.IsExternalAbort,
  ArmFull.Functions.ROR_C,
  ArmFull.Functions.ReservedEncoding,
  ArmFull.Functions.TPIDRPRW_NS_read,
  ArmFull.Functions.__set_CNTV_CTL_EL0,
  ArmFull.Functions.undefined_DescriptorType,
  ArmFull.Functions.undefined_MemAttrHints,
  ArmFull.Functions.undefined_S2AccessControls
]
