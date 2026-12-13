module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P03
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L11P03

/-! SummaryAuto summaries: 18 functions at call-depth level 12, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-12 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_PhysicalSErrorSyndrome,
  ArmFull.Functions.AArch64_SyncExternalAbortTarget,
  ArmFull.Functions.AIFSR_read,
  ArmFull.Functions.BankedRegisterAccessValid,
  ArmFull.Functions.CONTEXTIDR_write,
  ArmFull.Functions.CurrentSVL_read,
  ArmFull.Functions.DebugTarget,
  ArmFull.Functions.ICC_AP1R_EL1_set,
  ArmFull.Functions.ICC_BPR1_EL1_write,
  ArmFull.Functions.ICC_CTLR_EL1_write,
  ArmFull.Functions.ICC_SRE_EL1_read,
  ArmFull.Functions.IFSR_write,
  ArmFull.Functions.NMRR_write,
  ArmFull.Functions.S1TranslationRegime__1,
  ArmFull.Functions.TPIDRPRW_read,
  ArmFull.Functions.TTBCR2_write,
  ArmFull.Functions.TranslationRegime,
  ArmFull.Functions.decode_aarch32_instrs_DSB_A1enc_A_txt
]
