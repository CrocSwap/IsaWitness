module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 47 functions at call-depth level 1, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AMAIR0_NS_read,
  ArmFull.Functions.CCSIDR2_write,
  ArmFull.Functions.DBGDTRRXext_write,
  ArmFull.Functions.HMAIR0_write,
  ArmFull.Functions.ICC_SGI0R_write,
  ArmFull.Functions.ID_DFR1_write,
  ArmFull.Functions.MAIR0_S_write,
  ArmFull.Functions.PhysicalCountInt,
  ArmFull.Functions.end_translation,
  ArmFull.Functions.undefined_NMRR_Type,
  ArmFull.Functions.AArch32_VAIsOutOfRange,
  ArmFull.Functions.AMCNTENCLR0_write,
  ArmFull.Functions.CNTHV_CTL_read,
  ArmFull.Functions.DBGWVR_read,
  ArmFull.Functions.ELR_hyp_read,
  ArmFull.Functions.FPThree,
  ArmFull.Functions.ICC_BPR1_NS_read,
  ArmFull.Functions.ID_ISAR2_read,
  ArmFull.Functions.NMRR_NS_write,
  ArmFull.Functions.SDER32_EL3_read,
  ArmFull.Functions.SPSR_hyp_write,
  ArmFull.Functions.__Reset,
  ArmFull.Functions.undefined_GPTTable,
  ArmFull.Functions.AMEVCNTR0_EL0_read,
  ArmFull.Functions.CNTVOFF_write,
  ArmFull.Functions.DLR_write,
  ArmFull.Functions.HACR_write,
  ArmFull.Functions.ICC_DIR_write,
  ArmFull.Functions.ICH_MISR_write,
  ArmFull.Functions.ID_MMFR5_write,
  ArmFull.Functions.PMCNTENSET_read,
  ArmFull.Functions.TTBCR_NS_write,
  ArmFull.Functions.__GIC_AcknowledgeInterrupt,
  ArmFull.Functions.undefined_GCSInstruction,
  ArmFull.Functions.write_gpr,
  ArmFull.Functions.AArch64_S1AMECFault,
  ArmFull.Functions.C47PickMOPSOVERLAP31,
  ArmFull.Functions.DBGBXVR_read,
  ArmFull.Functions.ERXMISC5_read,
  ArmFull.Functions.HSCTLR_read,
  ArmFull.Functions.ICH_AP0R_EL2_SysRegRead_52a53932b4c339f0,
  ArmFull.Functions.ICV_PMR_read,
  ArmFull.Functions.MIDR_read,
  ArmFull.Functions.PredicateElement,
  ArmFull.Functions.TTBR0_EL2_read,
  ArmFull.Functions.read_gpr,
  ArmFull.Functions.undefined_Permissions
]
