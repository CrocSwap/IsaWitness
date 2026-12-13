module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 58 functions at call-depth level 1, about 6 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.ACTLR2_NS_write,
  ArmFull.Functions.CNTKCTL_write,
  ArmFull.Functions.DBGOSECCR_write,
  ArmFull.Functions.ICC_EOIR0_write,
  ArmFull.Functions.ICC_IAR1_write,
  ArmFull.Functions.ICH_EISR_write,
  ArmFull.Functions.ICH_HCR_write,
  ArmFull.Functions.ID_ISAR1_write,
  ArmFull.Functions.InitVariantImplemented,
  ArmFull.Functions.PACInvSub,
  ArmFull.Functions.PMUSERENR_read,
  ArmFull.Functions.SP_read,
  ArmFull.Functions.VBAR_NS_read,
  ArmFull.Functions.__CheckForEmulatorTermination,
  ArmFull.Functions.undefined_AccessType,
  ArmFull.Functions.undefined_CachePASpace,
  ArmFull.Functions.undefined_DeviceType,
  ArmFull.Functions.C47PickWBOVERLAPST,
  ArmFull.Functions.CNTV_CVAL_read,
  ArmFull.Functions.DSPSR_read,
  ArmFull.Functions.FPExpCoefficient_read,
  ArmFull.Functions.HCR2_read,
  ArmFull.Functions.ICC_AP1R_NS_read,
  ArmFull.Functions.ICC_HPPIR1_read,
  ArmFull.Functions.ICV_HPPIR1_read,
  ArmFull.Functions.InstructionSynchronizationBarrier,
  ArmFull.Functions.PMUSERENR_write,
  ArmFull.Functions.TTBCR_NS_read,
  ArmFull.Functions.__DefaultCond,
  ArmFull.Functions.undefined_SCTLRType,
  ArmFull.Functions.BitGroup,
  ArmFull.Functions.CNTHPS_CTL_write,
  ArmFull.Functions.DBGCLAIMCLR_write,
  ArmFull.Functions.ERXMISC2_write,
  ArmFull.Functions.FPConvertNaN,
  ArmFull.Functions.ICV_RPR_write,
  ArmFull.Functions.ID_PFR1_write,
  ArmFull.Functions.IsAsyncAbort,
  ArmFull.Functions.IsExclusiveLocal,
  ArmFull.Functions.PMCEID3_read,
  ArmFull.Functions.PredCountTest,
  ArmFull.Functions.execute_aarch32_instrs_UDF_Op_A_txt,
  ArmFull.Functions.undefined_ICC_SRE_Type,
  ArmFull.Functions.undefined_MemAtomicOp,
  ArmFull.Functions.ADFSR_NS_read,
  ArmFull.Functions.C47PickMOPSOVERLAP31,
  ArmFull.Functions.CSSELR_NS_write,
  ArmFull.Functions.DBGDTRRXext_read,
  ArmFull.Functions.DFAR_NS_read,
  ArmFull.Functions.ERXMISC3_read,
  ArmFull.Functions.HCPTR_read,
  ArmFull.Functions.ICV_BPR0_read,
  ArmFull.Functions.ID_ISAR3_read,
  ArmFull.Functions.PMEVTYPER_set,
  ArmFull.Functions.PRRR_NS_write,
  ArmFull.Functions.SETPostSizeChoice,
  ArmFull.Functions.TPIDRURW_NS_read,
  ArmFull.Functions.VDFSR_write
]
