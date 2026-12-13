module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01

/-! SummaryAuto summaries: 5 functions at call-depth level 10, about 5 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-10 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.IsSCTLR2EL2Enabled,
  ArmFull.Functions.SecurityStateAtEL,
  ArmFull.Functions.SelfHostedExtendedBPWPEnabled,
  ArmFull.Functions.UsePrimarySpaceEL10,
  ArmFull.Functions.__get_ID_AA64ISAR0_EL1
]
