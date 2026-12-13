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
  ArmFull.Functions.AMCFGR_read,
  ArmFull.Functions.CLIDR_write,
  ArmFull.Functions.DBGDTRTXint_write,
  ArmFull.Functions.ERXFR_read,
  ArmFull.Functions.FPZero,
  ArmFull.Functions.ICC_BPR1_S_write,
  ArmFull.Functions.MIDR_write,
  ArmFull.Functions.RBankSelect,
  ArmFull.Functions.TPIDRPRW_NS_write,
  ArmFull.Functions.VTCR_write,
  ArmFull.Functions.undefined_DeviceType,
  ArmFull.Functions.undefined_TLBIOp,
  ArmFull.Functions.C47PickLDPOVERLAP,
  ArmFull.Functions.DBGBVR_read,
  ArmFull.Functions.ERXMISC4_read,
  ArmFull.Functions.HRMR_read,
  ArmFull.Functions.ICC_SRE_S_read,
  ArmFull.Functions.ID_ISAR4_read,
  ArmFull.Functions.PACSub,
  ArmFull.Functions.SETSizeChoice,
  ArmFull.Functions.VDISR_write,
  ArmFull.Functions.undefined_CacheType,
  ArmFull.Functions.undefined_SecurityState,
  ArmFull.Functions.C47PickBASEOVERLAP,
  ArmFull.Functions.ContiguousSize,
  ArmFull.Functions.ERXMISC0_write,
  ArmFull.Functions.HIFAR_write,
  ArmFull.Functions.ICC_RPR_write,
  ArmFull.Functions.ID_ISAR2_write,
  ArmFull.Functions.PACCellInvShuffle,
  ArmFull.Functions.SDER32_EL3_write,
  ArmFull.Functions.__set_MDSELR_EL1,
  ArmFull.Functions.undefined_MemType,
  ArmFull.Functions.AIFSR_NS_write,
  ArmFull.Functions.CNTHCTL_read,
  ArmFull.Functions.DBGOSECCR_read,
  ArmFull.Functions.ERXMISC7_read,
  ArmFull.Functions.HSTR_read,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_be89bf34888417e0,
  ArmFull.Functions.ICH_VMCR_read,
  ArmFull.Functions.ID_ISAR3_read,
  ArmFull.Functions.PACCellShuffle,
  ArmFull.Functions.SETPostSizeChoice,
  ArmFull.Functions.VTCR_read,
  ArmFull.Functions.undefined_DescriptorType,
  ArmFull.Functions.undefined_TLBIMemAttr
]
