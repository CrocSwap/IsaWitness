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
  ArmFull.Functions.AMCFGR_read,
  ArmFull.Functions.AMCNTENCLR0_read,
  ArmFull.Functions.BitDeposit,
  ArmFull.Functions.DBGBXVR_set,
  ArmFull.Functions.DBGPRCR_write,
  ArmFull.Functions.EDSCR_write,
  ArmFull.Functions.ERXMISC5_write,
  ArmFull.Functions.FPEXC_write,
  ArmFull.Functions.ICH_LR_set,
  ArmFull.Functions.ICH_VMCR_write,
  ArmFull.Functions.ICV_HPPIR0_write,
  ArmFull.Functions.ID_PFR2_write,
  ArmFull.Functions.IsSecondStage,
  ArmFull.Functions.PMOVSSET_read,
  ArmFull.Functions.RBankSelect,
  ArmFull.Functions.__get_selected_SPMACCESSR_EL3_field,
  ArmFull.Functions.undefined_GPTEntry,
  ArmFull.Functions.undefined_MemOp,
  ArmFull.Functions.undefined_PrefetchHint,
  ArmFull.Functions.undefined_TTBR0_Type,
  ArmFull.Functions.AArch64_ImpDefSysRegRead,
  ArmFull.Functions.AMAIR0_NS_write,
  ArmFull.Functions.CPYSizeChoice,
  ArmFull.Functions.DBGOSLSR_read,
  ArmFull.Functions.ERXMISC4_read,
  ArmFull.Functions.ERXSTATUS_read,
  ArmFull.Functions.FPThree,
  ArmFull.Functions.ICC_BPR1_NS_read,
  ArmFull.Functions.ICC_SRE_S_read,
  ArmFull.Functions.ID_MMFR1_read,
  ArmFull.Functions.execute_aarch32_instrs_SETPAN_Op_A_txt,
  ArmFull.Functions.AMAIR1_NS_read,
  ArmFull.Functions.C47PickBASEOVERLAP,
  ArmFull.Functions.DBGOSDLR_write,
  ArmFull.Functions.ELR_hyp_write,
  ArmFull.Functions.FPPointFive,
  ArmFull.Functions.ICC_EOIR1_write,
  ArmFull.Functions.ICC_SGI1R_write,
  ArmFull.Functions.MPAM3_EL3_write,
  ArmFull.Functions.PMEVTYPER_read,
  ArmFull.Functions.PRRR_NS_read,
  ArmFull.Functions.__SetThisInstrDetails,
  ArmFull.Functions.__set_CNTHVS_CTL_EL2,
  ArmFull.Functions.__set_MDSELR_EL1,
  ArmFull.Functions.undefined_S1PORType,
  ArmFull.Functions.AIFSR_NS_write,
  ArmFull.Functions.ERRIDR_read,
  ArmFull.Functions.HDFAR_read,
  ArmFull.Functions.HSCTLR_read,
  ArmFull.Functions.ICH_LR_read,
  ArmFull.Functions.ID_AFR0_read,
  ArmFull.Functions.ID_PFR0_read,
  ArmFull.Functions.PMOVS_write,
  ArmFull.Functions.PredicateElement,
  ArmFull.Functions.__UNKNOWN_boolean,
  ArmFull.Functions.undefined_CacheOpScope,
  ArmFull.Functions.undefined_ExtendType,
  ArmFull.Functions.undefined_MoveWideOp
]
