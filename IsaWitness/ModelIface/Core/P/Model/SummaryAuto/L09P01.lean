module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P01
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L08P01

/-! SummaryAuto summaries: 10 functions at call-depth level 9, about 3 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-9 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_DecodeDescriptorType,
  ArmFull.Functions.AArch64_GenerateDebugExceptionsFrom,
  ArmFull.Functions.AArch64_OAOutOfRange,
  ArmFull.Functions.AArch64_S2TxSZFaults,
  ArmFull.Functions.C27bConstrainControl,
  ArmFull.Functions.EL2Enabled,
  ArmFull.Functions.ELFromM32,
  ArmFull.Functions.IsContextMatchingBreakpoint,
  ArmFull.Functions.PMUOverflowCondition,
  ArmFull.Functions.ProfilingBufferOwner
]
