module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P06
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P06

/-! SummaryAuto summaries: 26 functions at call-depth level 7, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-7 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_AbortSyndrome,
  ArmFull.Functions.AArch32_SelfHostedSecurePrivilegedInvasiveDebugEnabled,
  ArmFull.Functions.AArch32_SystemAccessTrapSyndrome,
  ArmFull.Functions.AArch64_AArch32SystemAccessTrapSyndrome,
  ArmFull.Functions.AArch64_BlockBBMSupportLevel,
  ArmFull.Functions.AArch64_HaveS2TG,
  ArmFull.Functions.AArch64_PACEffectiveTxSZ,
  ArmFull.Functions.AArch64_PAMax,
  ArmFull.Functions.AArch64_S1DecodeTG0,
  ArmFull.Functions.AArch64_S1DecodeTG1,
  ArmFull.Functions.AArch64_SystemAccessTrapSyndrome,
  ArmFull.Functions.ELUsingAArch32,
  ArmFull.Functions.ELUsingAArch32K,
  ArmFull.Functions.ExternalSecureInvasiveDebugEnabled,
  ArmFull.Functions.FPCR_read,
  ArmFull.Functions.FPSCR_read,
  ArmFull.Functions.GetBRBENumRecords,
  ArmFull.Functions.GetNumEventCounters,
  ArmFull.Functions.HaveSecureState,
  ArmFull.Functions.MaxBlockSizeCopiedBytes,
  ArmFull.Functions.NumBreakpointsImplemented,
  ArmFull.Functions.NumWatchpointsImplemented,
  ArmFull.Functions.S1TLBLookup,
  ArmFull.Functions.S2TLBLookup,
  ArmFull.Functions.SPEGetDataSourcePayloadSize,
  ArmFull.Functions.SPEGetEventsPayloadSize
]
