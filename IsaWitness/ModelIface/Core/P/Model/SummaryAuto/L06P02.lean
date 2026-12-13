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

/-! SummaryAuto summaries: 15 functions at call-depth level 6, about 4 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-6 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_S1TxSZFaults,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_6269036dfbd59a24,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_bc02f6fe6d8b784f,
  ArmFull.Functions.CPYOptionA,
  ArmFull.Functions.ConditionSyndrome,
  ArmFull.Functions.DCInstNeedsTranslation,
  ArmFull.Functions.InsertIESBBeforeException,
  ArmFull.Functions.MemHasTransactionalAccess,
  ArmFull.Functions.SecureOnlyImplementation,
  ArmFull.Functions.__get_FPEXC32_EL2,
  ArmFull.Functions.__get_PMSDSFR_EL1,
  ArmFull.Functions.__get_SCTLR_NS,
  ArmFull.Functions.__set_PMSNEVFR_EL1,
  ArmFull.Functions.__set_SCTLR_S,
  ArmFull.Functions.decode_aarch32_instrs_SSBB_T1enc_A_txt
]
