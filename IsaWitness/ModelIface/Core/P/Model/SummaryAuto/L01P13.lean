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
  ArmFull.Functions.CNTHVS_CTL_write,
  ArmFull.Functions.DBGBCR_set,
  ArmFull.Functions.FPSCR_write,
  ArmFull.Functions.HCR_write,
  ArmFull.Functions.ICC_IGRPEN1_NS_write,
  ArmFull.Functions.ICC_PMR_write,
  ArmFull.Functions.ICV_AP0R_set,
  ArmFull.Functions.ICV_BPR0_write,
  ArmFull.Functions.ID_MMFR4_write,
  ArmFull.Functions.PMCEID2_read,
  ArmFull.Functions.PhysicalCountInt,
  ArmFull.Functions.RShr,
  ArmFull.Functions.SPSR_hyp_read,
  ArmFull.Functions.__UNKNOWN_PMGtype,
  ArmFull.Functions.undefined_S2PIRType,
  ArmFull.Functions.BitExtract,
  ArmFull.Functions.C47PickDATAOVERLAP,
  ArmFull.Functions.HACTLR_read,
  ArmFull.Functions.HIFAR_read,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_e9c19cba17805bc5,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegRead_7e396ec20ce46cc8,
  ArmFull.Functions.ID_ISAR0_read,
  ArmFull.Functions.ID_ISAR4_read,
  ArmFull.Functions.ID_PFR1_read,
  ArmFull.Functions.IsExclusiveGlobal,
  ArmFull.Functions.LS64InstructionSyndrome,
  ArmFull.Functions.PMSELR_write,
  ArmFull.Functions.TRFCR_read,
  ArmFull.Functions.__get_MPAMIDR_EL1,
  ArmFull.Functions.__set_MDSCR_EL1,
  ArmFull.Functions.return_exception,
  ArmFull.Functions.undefined_CacheType,
  ArmFull.Functions.undefined_InstrSet,
  ArmFull.Functions.undefined_TMFailure,
  ArmFull.Functions.AArch64_ReportTagCheckFault,
  ArmFull.Functions.AIFSR_NS_read,
  ArmFull.Functions.AMUSERENR_write,
  ArmFull.Functions.C47PickRESTnSZ,
  ArmFull.Functions.CNTHV_CTL_write,
  ArmFull.Functions.HACR_write,
  ArmFull.Functions.HIFAR_write,
  ArmFull.Functions.HSR_write,
  ArmFull.Functions.PACCellInvShuffle,
  ArmFull.Functions.PMOVS_read,
  ArmFull.Functions.TPIDRURO_NS_write,
  ArmFull.Functions.VFPExpandImm,
  ArmFull.Functions.undefined_SCTLR_Type,
  ArmFull.Functions.AMAIR1_NS_write,
  ArmFull.Functions.DBGCLAIMSET_read,
  ArmFull.Functions.HADFSR_read,
  ArmFull.Functions.ICC_HPPIR0_read,
  ArmFull.Functions.ICC_IAR1_read,
  ArmFull.Functions.ICV_CTLR_read,
  ArmFull.Functions.IsDebugException,
  ArmFull.Functions.PMCR_write,
  ArmFull.Functions.VTCR_read,
  ArmFull.Functions.undefined_ShiftType
]
