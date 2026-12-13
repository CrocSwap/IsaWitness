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
  ArmFull.Functions.AArch64_FaultSyndrome,
  ArmFull.Functions.AArch64_RouteToSErrorOffset,
  ArmFull.Functions.ACTLR_write,
  ArmFull.Functions.AMAIR1_read,
  ArmFull.Functions.CNTP_CVAL_read,
  ArmFull.Functions.CheckMOPSEnabled,
  ArmFull.Functions.DFAR_write,
  ArmFull.Functions.GCSPCREnabled,
  ArmFull.Functions.ICC_AP1R_read,
  ArmFull.Functions.ICC_BPR1_read,
  ArmFull.Functions.ICC_IGRPEN1_EL1_write,
  ArmFull.Functions.IFAR_read,
  ArmFull.Functions.IsOriginalSVEEnabled,
  ArmFull.Functions.PRRR_write,
  ArmFull.Functions.SPE_PMBIDR_P_Read,
  ArmFull.Functions.TPIDRURW_read,
  ArmFull.Functions.TTBR0_write,
  ArmFull.Functions.WFETrapDelay
]
