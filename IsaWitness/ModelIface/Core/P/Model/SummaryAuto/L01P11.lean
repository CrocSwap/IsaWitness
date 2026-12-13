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
  ArmFull.Functions.AESSubBytes,
  ArmFull.Functions.AMEVCNTR1_read,
  ArmFull.Functions.DBGDRAR_write,
  ArmFull.Functions.ERRIDR_write,
  ArmFull.Functions.ERXMISC1_write,
  ArmFull.Functions.HSCTLR_write,
  ArmFull.Functions.ICV_IGRPEN0_write,
  ArmFull.Functions.MAIR0_S_write,
  ArmFull.Functions.MPIDR_write,
  ArmFull.Functions.PMCEID0_read,
  ArmFull.Functions.PMINTEN_read,
  ArmFull.Functions.SPEEmptyRecord,
  ArmFull.Functions.SetBTypeNext,
  ArmFull.Functions.ZT0_read,
  ArmFull.Functions.__GIC_InterruptPending,
  ArmFull.Functions.undefined_FPUnaryOp,
  ArmFull.Functions.undefined_S1AccessControls,
  ArmFull.Functions.AIDR_read,
  ArmFull.Functions.ERXMISC2_read,
  ArmFull.Functions.HACR_read,
  ArmFull.Functions.ICV_IGRPEN1_read,
  ArmFull.Functions.ID_DFR0_read,
  ArmFull.Functions.MPAM3_EL3_read,
  ArmFull.Functions.PMCNTEN_write,
  ArmFull.Functions.PMOVSSET_write,
  ArmFull.Functions.Poly32Mod2,
  ArmFull.Functions.ResetSVEState,
  ArmFull.Functions.SPESampleSIMDFPLoadStore,
  ArmFull.Functions.undefined_FPMaxMinOp,
  ArmFull.Functions.undefined_MemTagType,
  ArmFull.Functions.ContiguousSize,
  ArmFull.Functions.FloorPow2,
  ArmFull.Functions.HCR2_write,
  ArmFull.Functions.HRMR_write,
  ArmFull.Functions.ICC_AP1R_NS_set,
  ArmFull.Functions.ICC_DIR_write,
  ArmFull.Functions.ICC_IGRPEN1_S_write,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegWrite_20248cc458e10785,
  ArmFull.Functions.ICV_IGRPEN1_write,
  ArmFull.Functions.ID_MMFR5_write,
  ArmFull.Functions.PMOVSR_read,
  ArmFull.Functions.undefined_FPRounding,
  ArmFull.Functions.undefined_GCSInstruction,
  ArmFull.Functions.ACTLR2_NS_read,
  ArmFull.Functions.C47PickDEVPAGE2,
  ArmFull.Functions.DBGBXVR_read,
  ArmFull.Functions.FPEXC_read,
  ArmFull.Functions.FPSCR_read__1,
  ArmFull.Functions.HTPIDR_read,
  ArmFull.Functions.ICC_EOIR0_read,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_52a53932b4c339f0,
  ArmFull.Functions.TTBCR2_NS_read,
  ArmFull.Functions.__GIC_ClearActiveInterrupt,
  ArmFull.Functions.__set_BRBTGTINJ_EL1,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_axflag,
  ArmFull.Functions.take_exception,
  ArmFull.Functions.undefined_LogicalOp
]
