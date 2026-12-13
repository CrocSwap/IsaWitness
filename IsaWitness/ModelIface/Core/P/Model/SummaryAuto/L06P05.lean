module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P02
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P02

/-! SummaryAuto summaries: 16 functions at call-depth level 6, about 4 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-6 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_EL2Enabled,
  ArmFull.Functions.AArch64_HaveS1TG,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_3a4a4f972b395f75,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_8b9bd86620491fc7,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_e549f9ca48c70852,
  ArmFull.Functions.BRBEBranchOnISB,
  ArmFull.Functions.DBGDTR_EL0_read__1,
  ArmFull.Functions.GetPendingPhysicalSError,
  ArmFull.Functions.JMCR_SysRegWrite32_5cdfe87c581e3185,
  ArmFull.Functions.SETOptionA,
  ArmFull.Functions.__UNKNOWN_TLBLine,
  ArmFull.Functions.__get_PMCR,
  ArmFull.Functions.__get_SCTLR,
  ArmFull.Functions.__set_FPEXC32_EL2,
  ArmFull.Functions.__set_SCTLR_EL2,
  ArmFull.Functions.decode_aarch32_instrs_SB_T1enc_A_txt
]
