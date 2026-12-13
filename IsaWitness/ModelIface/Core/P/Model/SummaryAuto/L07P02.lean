module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P05
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P05

/-! SummaryAuto summaries: 2 functions at call-depth level 7, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-7 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_SystemAccessTrapSyndrome,
  ArmFull.Functions.AArch64_SystemAccessTrapSyndrome
]
