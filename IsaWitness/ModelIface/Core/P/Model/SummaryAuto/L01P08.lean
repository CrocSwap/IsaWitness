module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core

/-! SummaryAuto summaries: 30 functions at call-depth level 1, about 6 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-1 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ImpDefSysInstr128,
  ArmFull.Functions.ERXADDR2_write,
  ArmFull.Functions.HTPIDR_write,
  ArmFull.Functions.SCTLR_NS_write,
  ArmFull.Functions.undefined_ICC_BPR1_Type,
  ArmFull.Functions.AArch64_S1DisabledOutputMECID,
  ArmFull.Functions.CNTVOFF_read,
  ArmFull.Functions.ELR_hyp_read,
  ArmFull.Functions.ExternalInvasiveDebugEnabled,
  ArmFull.Functions.HSR_read,
  ArmFull.Functions.HTRFCR_read,
  ArmFull.Functions.ICC_IGRPEN1_S_read,
  ArmFull.Functions.ICV_BPR1_read,
  ArmFull.Functions.ICV_DIR_read,
  ArmFull.Functions.PMEVCNTR_set,
  ArmFull.Functions.CSSELR_NS_read,
  ArmFull.Functions.ICC_SRE_S_write,
  ArmFull.Functions.ICH_VTR_write,
  ArmFull.Functions.__get_selected_SPMACCESSR_EL1_field,
  ArmFull.Functions.mapvpmw,
  ArmFull.Functions.CCSIDR2_read,
  ArmFull.Functions.CNTHP_CTL_read,
  ArmFull.Functions.ERXMISC1_read,
  ArmFull.Functions.ICC_AP0R_read,
  ArmFull.Functions.ICC_BPR0_read,
  ArmFull.Functions.ID_ISAR1_read,
  ArmFull.Functions.ID_ISAR5_read,
  ArmFull.Functions.SCTLR_NS_read,
  ArmFull.Functions.SPEStopCounter,
  ArmFull.Functions.undefined_TTBCR_Type
]
