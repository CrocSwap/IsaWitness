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
  ArmFull.Functions.AArch64_GenerateDebugExceptions,
  ArmFull.Functions.AArch64_S1E0POEnabled,
  ArmFull.Functions.ADFSR_read,
  ArmFull.Functions.AMAIR1_write,
  ArmFull.Functions.CNTP_CVAL_write,
  ArmFull.Functions.CountPMUEvents,
  ArmFull.Functions.DFSR_read,
  ArmFull.Functions.HaltingAllowed,
  ArmFull.Functions.ICC_AP1R_set,
  ArmFull.Functions.ICC_BPR1_write,
  ArmFull.Functions.ICC_IGRPEN1_read,
  ArmFull.Functions.IFAR_write,
  ArmFull.Functions.IsSMEEnabled,
  ArmFull.Functions.Rmode_read,
  ArmFull.Functions.SPSRaccessValid,
  ArmFull.Functions.TPIDRURW_write,
  ArmFull.Functions.TTBR1_read,
  ArmFull.Functions.__set_CNTP_CTL
]
