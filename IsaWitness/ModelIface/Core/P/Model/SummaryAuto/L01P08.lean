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
  ArmFull.Functions.AESSubBytes,
  ArmFull.Functions.C47PickWBOVERLAPLD,
  ArmFull.Functions.DBGDRAR_write,
  ArmFull.Functions.ERXCTLR2_write,
  ArmFull.Functions.FPSCR_write,
  ArmFull.Functions.ICC_BPR0_write,
  ArmFull.Functions.ICH_LR_set,
  ArmFull.Functions.ID_AFR0_write,
  ArmFull.Functions.IsSecondStage,
  ArmFull.Functions.PMUSERENR_read,
  ArmFull.Functions.SpeculationBarrier,
  ArmFull.Functions.VMPIDR_write,
  ArmFull.Functions.undefined_DACR_Type,
  ArmFull.Functions.undefined_SystemHintOp,
  ArmFull.Functions.C47PickDATAOVERLAP,
  ArmFull.Functions.DBGAUTHSTATUS_read,
  ArmFull.Functions.ERXMISC2_read,
  ArmFull.Functions.HMAIR1_read,
  ArmFull.Functions.ICC_SGI1R_read,
  ArmFull.Functions.ID_DFR0_read,
  ArmFull.Functions.MVFR0_read,
  ArmFull.Functions.RecipEstimate,
  ArmFull.Functions.VBAR_NS_write,
  ArmFull.Functions.undefined_CSSELR_Type,
  ArmFull.Functions.undefined_SCTLRType,
  ArmFull.Functions.BitGroup,
  ArmFull.Functions.ClearEventRegister,
  ArmFull.Functions.ERXCTLR_write,
  ArmFull.Functions.HDCR_write,
  ArmFull.Functions.ICC_IGRPEN1_S_write,
  ArmFull.Functions.ID_ISAR0_write,
  ArmFull.Functions.MVFR2_write,
  ArmFull.Functions.RotCell,
  ArmFull.Functions.__set_CNTP_CTL_S,
  ArmFull.Functions.undefined_MemAtomicOp,
  ArmFull.Functions.AESMixColumns,
  ArmFull.Functions.CLIDR_read,
  ArmFull.Functions.DBGDTRTXext_write,
  ArmFull.Functions.ERXMISC3_read,
  ArmFull.Functions.HPFAR_read,
  ArmFull.Functions.ICC_SRE_NS_read,
  ArmFull.Functions.MAIR0_S_read,
  ArmFull.Functions.PRRR_NS_write,
  ArmFull.Functions.VMPIDR_read,
  ArmFull.Functions.undefined_Constraint,
  ArmFull.Functions.undefined_ShiftType
]
