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
  ArmFull.Functions.AArch64_ChkFeat,
  ArmFull.Functions.AArch64_ReportException,
  ArmFull.Functions.ACTLR_read,
  ArmFull.Functions.AMAIR0_write,
  ArmFull.Functions.CNTP_CTL_write,
  ArmFull.Functions.CSSELR_write,
  ArmFull.Functions.DFAR_read,
  ArmFull.Functions.EffectiveTCMA,
  ArmFull.Functions.ICC_IGRPEN1_EL1_read,
  ArmFull.Functions.ICC_SRE_write,
  ArmFull.Functions.IsFullA64Enabled,
  ArmFull.Functions.PRRR_read,
  ArmFull.Functions.SPESampleAddAddressPCVirtual,
  ArmFull.Functions.TPIDRURO_write,
  ArmFull.Functions.TTBR0_read,
  ArmFull.Functions.VBAR_write,
  ArmFull.Functions.genMPAM
]
