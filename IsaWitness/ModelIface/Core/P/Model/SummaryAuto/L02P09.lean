module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17

/-! SummaryAuto summaries: 41 functions at call-depth level 2, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_EncodeSyncErrorSyndrome,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_90b97336851e0b89,
  ArmFull.Functions.ConstrainUnpredictableInteger,
  ArmFull.Functions.FPDecodeRounding,
  ArmFull.Functions.HaveBit128PMULLExt,
  ArmFull.Functions.HaveExtendedECDebugEvents,
  ArmFull.Functions.HaveFeatMOPS,
  ArmFull.Functions.HaveMPAMExt,
  ArmFull.Functions.HaveNoninvasiveDebugAuth,
  ArmFull.Functions.HavePAN3Ext,
  ArmFull.Functions.HaveSHA3Ext,
  ArmFull.Functions.HaveSVE2p1,
  ArmFull.Functions.HaveV82Debug,
  ArmFull.Functions.IsAsyncAbort__1,
  ArmFull.Functions.Qin_read,
  ArmFull.Functions.SetPSTATE_ZA,
  ArmFull.Functions.WaitForEventUntilDelay,
  ArmFull.Functions.__set_selected_PMEVTYPER,
  ArmFull.Functions.undefined_S1TTWParams,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_0efd385ac3f50aa7,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7,
  ArmFull.Functions.DFAR_S_write,
  ArmFull.Functions.EncodeSDFSC,
  ArmFull.Functions.Have56BitPAExt,
  ArmFull.Functions.HaveAIEExt,
  ArmFull.Functions.HaveDoubleFault2Ext,
  ArmFull.Functions.HaveFeatCMOW,
  ArmFull.Functions.HaveGCS,
  ArmFull.Functions.HaveNV2Ext,
  ArmFull.Functions.HavePACIMPGeneric,
  ArmFull.Functions.HaveS2PIExt,
  ArmFull.Functions.HaveSVE2AES,
  ArmFull.Functions.HaveTHExt,
  ArmFull.Functions.ICH_AP1R_SysRegWrite32_4eff4ec729dbfa39,
  ArmFull.Functions.NextInstrAddr,
  ArmFull.Functions.ReportedPARAttrs,
  ArmFull.Functions.SetPSTATE_SM,
  ArmFull.Functions.TweakInvShuffle,
  ArmFull.Functions.__UNKNOWN_GPTTable,
  ArmFull.Functions.__set_CNTV_CTL,
  ArmFull.Functions.undefined_GPTTLBLine
]
