module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L07P01

/-! SummaryAuto summaries: 26 functions at call-depth level 8, about 6 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-8 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_BlockDescSupported,
  ArmFull.Functions.AArch64_BlocknTFaults,
  ArmFull.Functions.AArch64_PhysicalAddressSize,
  ArmFull.Functions.AArch64_S1TTWParamsEL3,
  ArmFull.Functions.AArch64_S2CheckPermissions,
  ArmFull.Functions.AArch64_S2DecodeTG0,
  ArmFull.Functions.AArch64_S2InvalidSL,
  ArmFull.Functions.AArch64_S2MinTxSZ,
  ArmFull.Functions.BFMulH,
  ArmFull.Functions.BRB_IALL,
  ArmFull.Functions.C27bReservedControl,
  ArmFull.Functions.ClearPendingVirtualSError,
  ArmFull.Functions.ContextMatchingBreakpointRange,
  ArmFull.Functions.DebugTargetFrom,
  ArmFull.Functions.DoubleLockStatus,
  ArmFull.Functions.EffectiveSCR_EL3_NS,
  ArmFull.Functions.ExternalRootInvasiveDebugEnabled,
  ArmFull.Functions.ExternalSecureNoninvasiveDebugEnabled,
  ArmFull.Functions.FPAdd_BF16,
  ArmFull.Functions.FPDefaultNaN,
  ArmFull.Functions.GPCRegistersConsistent,
  ArmFull.Functions.IsSecureEL2Enabled,
  ArmFull.Functions.IsVirtualSErrorPending,
  ArmFull.Functions.PMUCounterIsHyp,
  ArmFull.Functions.RegimeUsingAArch32,
  ArmFull.Functions.UpdateBranchRecordBuffer
]
