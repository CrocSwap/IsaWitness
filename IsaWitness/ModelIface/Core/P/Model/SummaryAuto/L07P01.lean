module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P06
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L06P06

/-! SummaryAuto summaries: 24 functions at call-depth level 7, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-7 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_AbortSyndrome,
  ArmFull.Functions.AArch32_SelfHostedSecurePrivilegedInvasiveDebugEnabled,
  ArmFull.Functions.AArch64_AArch32SystemAccessTrapSyndrome,
  ArmFull.Functions.AArch64_BlockBBMSupportLevel,
  ArmFull.Functions.AArch64_HaveS2TG,
  ArmFull.Functions.AArch64_PACEffectiveTxSZ,
  ArmFull.Functions.AArch64_PAMax,
  ArmFull.Functions.AArch64_S1DecodeTG0,
  ArmFull.Functions.AArch64_S1DecodeTG1,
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
