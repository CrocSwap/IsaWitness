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

/-! SummaryAuto summaries: 17 functions at call-depth level 12, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-12 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_GenerateDebugExceptions,
  ArmFull.Functions.AArch64_RLS2TTWParams,
  ArmFull.Functions.ACTLR2_write,
  ArmFull.Functions.AMAIR0_read,
  ArmFull.Functions.CNTP_CTL_read,
  ArmFull.Functions.CSSELR_read,
  ArmFull.Functions.DACR_write,
  ArmFull.Functions.EffectiveTBI,
  ArmFull.Functions.ICC_CTLR_write,
  ArmFull.Functions.ICC_SRE_read,
  ArmFull.Functions.IsD128Enabled,
  ArmFull.Functions.PAR_write,
  ArmFull.Functions.SCTLR_write,
  ArmFull.Functions.TPIDRURO_read,
  ArmFull.Functions.TTBCR_write,
  ArmFull.Functions.VBAR_read__2,
  ArmFull.Functions.execute_aarch32_instrs_CPS_OpT_AS_txt
]
