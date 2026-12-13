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
  ArmFull.Functions.AMCR_read,
  ArmFull.Functions.CNTHVS_CTL_write,
  ArmFull.Functions.DBGWCR_set,
  ArmFull.Functions.HPFAR_write,
  ArmFull.Functions.ICC_SRE_NS_write,
  ArmFull.Functions.ID_ISAR1_write,
  ArmFull.Functions.NMRR_NS_read,
  ArmFull.Functions.SCTLR_NS_write,
  ArmFull.Functions.__set_CNTPS_CTL_EL1,
  ArmFull.Functions.undefined_MBReqTypes,
  ArmFull.Functions.AArch64_ImpDefSysRegRead,
  ArmFull.Functions.AMCNTENSET0_write,
  ArmFull.Functions.CNTP_CTL_NS_read,
  ArmFull.Functions.DFSR_NS_read,
  ArmFull.Functions.DecodeBitMasks,
  ArmFull.Functions.FPExpCoefficient_read,
  ArmFull.Functions.ICC_AP1R_NS_read,
  ArmFull.Functions.ICH_ELRSR_read,
  ArmFull.Functions.ID_MMFR3_read,
  ArmFull.Functions.PMCEID2_write,
  ArmFull.Functions.__UNKNOWN_bit,
  ArmFull.Functions.undefined_ICC_CTLR_EL1_Type,
  ArmFull.Functions.AMCNTENCLR1_read,
  ArmFull.Functions.CNTHV_CTL_write,
  ArmFull.Functions.DBGWVR_set,
  ArmFull.Functions.FPTrigMAddCoefficient_read,
  ArmFull.Functions.ICC_BPR1_NS_write,
  ArmFull.Functions.ICH_VTR_write,
  ArmFull.Functions.ID_PFR1_write,
  ArmFull.Functions.PMCR_read,
  ArmFull.Functions.TPIDRURO_NS_write,
  ArmFull.Functions.VTTBR_EL2_write,
  ArmFull.Functions.undefined_Exception,
  ArmFull.Functions.undefined_TTBCR2_Type,
  ArmFull.Functions.AArch64_ContiguousBit,
  ArmFull.Functions.C47PickBPNOTCTXCMP,
  ArmFull.Functions.DACR_NS_read,
  ArmFull.Functions.FPEXC_read,
  ArmFull.Functions.ICC_AP0R_read,
  ArmFull.Functions.ICH_EISR_read,
  ArmFull.Functions.ID_AFR0_read,
  ArmFull.Functions.MPIDR_read,
  ArmFull.Functions.ROR_C,
  ArmFull.Functions.TPIDRURW_NS_read,
  ArmFull.Functions.asl_Int,
  ArmFull.Functions.undefined_MoveWideOp
]
