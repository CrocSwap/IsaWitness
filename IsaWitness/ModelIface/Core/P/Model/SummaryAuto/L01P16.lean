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
  ArmFull.Functions.C47PickNVNV1,
  ArmFull.Functions.CNTV_CTL_write,
  ArmFull.Functions.CONTEXTIDR_NS_write,
  ArmFull.Functions.CPYPreSizeChoice,
  ArmFull.Functions.DISR_write,
  ArmFull.Functions.HSTR_write,
  ArmFull.Functions.ICC_HSRE_write,
  ArmFull.Functions.ICC_SRE_NS_write,
  ArmFull.Functions.NMRR_NS_read,
  ArmFull.Functions.PMCNTEN_read,
  ArmFull.Functions.__set_GPCCR_EL3,
  ArmFull.Functions.undefined_SystemHintOp,
  ArmFull.Functions.AMEVCNTR1_set,
  ArmFull.Functions.C47PickLDPOVERLAP,
  ArmFull.Functions.CNTFRQ_read,
  ArmFull.Functions.DBGDCCINT_read,
  ArmFull.Functions.DBGVCR_read,
  ArmFull.Functions.ICC_ASGI1R_read,
  ArmFull.Functions.ICC_SGI1R_read,
  ArmFull.Functions.MVFR2_read,
  ArmFull.Functions.SDER32_EL3_read,
  ArmFull.Functions.__Reset,
  ArmFull.Functions.__set_BRBINFINJ_EL1,
  ArmFull.Functions.undefined_TTBR1_Type,
  ArmFull.Functions.undefined___InstrEnc,
  ArmFull.Functions.CACHE_OP,
  ArmFull.Functions.CNTFRQ_write,
  ArmFull.Functions.ClearEventRegister,
  ArmFull.Functions.DBGDSCRint_write,
  ArmFull.Functions.DBGWVR_set,
  ArmFull.Functions.DFSR_NS_write,
  ArmFull.Functions.DLR_write,
  ArmFull.Functions.FPTrigMAddCoefficient_read,
  ArmFull.Functions.ICC_CTLR_NS_write,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a,
  ArmFull.Functions.ID_ISAR0_write,
  ArmFull.Functions.PACSub1,
  ArmFull.Functions.PMCEID1_read,
  ArmFull.Functions.Split,
  ArmFull.Functions.__set_BRBSRCINJ_EL1,
  ArmFull.Functions.undefined_TTBCR2_Type,
  ArmFull.Functions.AArch64_ContiguousBit,
  ArmFull.Functions.AArch64_ImpDefSysRegWrite,
  ArmFull.Functions.AArch64_S1ICacheEnabled,
  ArmFull.Functions.CNTHCTL_read,
  ArmFull.Functions.DSPSR2_read,
  ArmFull.Functions.EDECCR_read,
  ArmFull.Functions.Elem_read,
  ArmFull.Functions.ExclusiveMonitorsStatus,
  ArmFull.Functions.ICC_SGI0R_read,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_9327d1291a4f4958,
  ArmFull.Functions.ICV_EOIR0_read,
  ArmFull.Functions.MVFR1_read,
  ArmFull.Functions.PMCNTENSET_write,
  ArmFull.Functions.PMINTENSET_write,
  ArmFull.Functions.SPESampleGeneralPurposeLoadStore,
  ArmFull.Functions.undefined_PASpace,
  ArmFull.Functions.undefined_TLBIMemAttr
]
