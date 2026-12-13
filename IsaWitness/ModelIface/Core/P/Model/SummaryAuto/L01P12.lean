module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 45 functions at call-depth level 1, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.CNTP_CVAL_NS_write,
  ArmFull.Functions.DISR_write,
  ArmFull.Functions.ERXMISC5_write,
  ArmFull.Functions.HADFSR_write,
  ArmFull.Functions.ICC_HPPIR0_write,
  ArmFull.Functions.ICH_VMCR_write,
  ArmFull.Functions.ID_MMFR0_write,
  ArmFull.Functions.PMCEID0_read,
  ArmFull.Functions.SPESampleMemSet,
  ArmFull.Functions.__GIC_InterruptPending,
  ArmFull.Functions.undefined_GPTEntry,
  ArmFull.Functions.write_gpr_bits,
  ArmFull.Functions.C47PickWBOVERLAPST,
  ArmFull.Functions.DBGDSCRint_read,
  ArmFull.Functions.EncodeGPCSC,
  ArmFull.Functions.HTRFCR_read,
  ArmFull.Functions.ICH_AP1R_EL2_SysRegRead_7e396ec20ce46cc8,
  ArmFull.Functions.ID_PFR1_read,
  ArmFull.Functions.PMCNTEN_write,
  ArmFull.Functions.ZT0_set,
  ArmFull.Functions.undefined_FPMaxMinOp,
  ArmFull.Functions.undefined_TTBR1_Type,
  ArmFull.Functions.AArch32_ITAdvance,
  ArmFull.Functions.ACTLR_NS_write,
  ArmFull.Functions.CACHE_OP,
  ArmFull.Functions.DBGDSCRint_write,
  ArmFull.Functions.ERXMISC6_write,
  ArmFull.Functions.HSR_write,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegWrite_1b21d2434fab897a,
  ArmFull.Functions.ID_MMFR1_write,
  ArmFull.Functions.PMCEID1_read,
  ArmFull.Functions.SPEStartCounter,
  ArmFull.Functions.start_translation,
  ArmFull.Functions.undefined_Regime,
  ArmFull.Functions.AMCNTENCLR1_write,
  ArmFull.Functions.CNTKCTL_read__1,
  ArmFull.Functions.DFAR_NS_read,
  ArmFull.Functions.FPSCR_read__1,
  ArmFull.Functions.ICC_BPR0_read,
  ArmFull.Functions.ICH_LR_read,
  ArmFull.Functions.ICV_CTLR_read,
  ArmFull.Functions.ID_MMFR2_read,
  ArmFull.Functions.PMCEID1_write,
  ArmFull.Functions.__GIC_ClearActiveInterrupt,
  ArmFull.Functions.undefined_GPCF
]
