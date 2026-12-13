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
  ArmFull.Functions.AMEVCNTR1_read,
  ArmFull.Functions.CNTKCTL_write,
  ArmFull.Functions.DFAR_NS_write,
  ArmFull.Functions.HSCTLR_write,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_59f0de8946000971,
  ArmFull.Functions.ID_ISAR3_write,
  ArmFull.Functions.PACInvSub,
  ArmFull.Functions.SETPreSizeChoice,
  ArmFull.Functions.__set_GPCCR_EL3,
  ArmFull.Functions.undefined_MemOp,
  ArmFull.Functions.AArch64_NextRandomTagBit,
  ArmFull.Functions.AMCR_write,
  ArmFull.Functions.CNTVOFF_read,
  ArmFull.Functions.DLR_read,
  ArmFull.Functions.EDSCR2_read,
  ArmFull.Functions.FPOnePointFive,
  ArmFull.Functions.ICC_ASGI1R_read,
  ArmFull.Functions.ICH_LRC_read,
  ArmFull.Functions.ID_MMFR5_read,
  ArmFull.Functions.PMCNTENCLR_write,
  ArmFull.Functions.__get_MPAMIDR_EL1,
  ArmFull.Functions.undefined_ICC_SRE_EL1_Type,
  ArmFull.Functions.AMCNTENSET1_read,
  ArmFull.Functions.CNTP_CTL_NS_write,
  ArmFull.Functions.DFSR_NS_write,
  ArmFull.Functions.FloorPow2,
  ArmFull.Functions.ICC_CTLR_NS_write,
  ArmFull.Functions.ICV_AP1R_set,
  ArmFull.Functions.IFAR_NS_write,
  ArmFull.Functions.PMEVTYPER_read,
  ArmFull.Functions.TRFCR_write,
  ArmFull.Functions.ZeroUnsignedSatQ,
  ArmFull.Functions.undefined_FPRounding,
  ArmFull.Functions.undefined_TimeStamp,
  ArmFull.Functions.AArch64_ImpDefSysRegWrite,
  ArmFull.Functions.C47PickDEVPAGE2,
  ArmFull.Functions.DBGBCR_read,
  ArmFull.Functions.FPMaxNormal,
  ArmFull.Functions.ICC_AP1R_S_read,
  ArmFull.Functions.ICH_HCR_read,
  ArmFull.Functions.ID_DFR1_read,
  ArmFull.Functions.MVFR1_read,
  ArmFull.Functions.ReservedEncoding,
  ArmFull.Functions.TTBCR2_NS_read,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_axflag,
  ArmFull.Functions.undefined_PASpace
]
