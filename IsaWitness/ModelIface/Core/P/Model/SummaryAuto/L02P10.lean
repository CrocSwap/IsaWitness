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
  ArmFull.Functions.AArch64_ExecutingERETInstr,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9b9b8289286b389f,
  ArmFull.Functions.DecodeDevice,
  ArmFull.Functions.FaultIsCorrected,
  ArmFull.Functions.HaveCNTSCExt,
  ArmFull.Functions.HaveFCADDExt,
  ArmFull.Functions.HaveFeatRPRES,
  ArmFull.Functions.HaveMPAMv1p1Ext,
  ArmFull.Functions.HavePACIMPAuth,
  ArmFull.Functions.HavePFAR,
  ArmFull.Functions.HaveSM3Ext,
  ArmFull.Functions.HaveSVEFP32MatMulExt,
  ArmFull.Functions.Havev8p4Debug,
  ArmFull.Functions.IsExternalAbort__1,
  ArmFull.Functions.ReportErrorAsIMPDEF,
  ArmFull.Functions.SignedSat,
  ArmFull.Functions.__UNKNOWN_GPTEntry,
  ArmFull.Functions.execute_aarch32_instrs_ISB_Op_A_txt,
  ArmFull.Functions.undefined_S2TTWParams,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_48d575ae64c47181,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_9dd8ffd73516d6df,
  ArmFull.Functions.D_read,
  ArmFull.Functions.ErrorIsSynchronized,
  ArmFull.Functions.HaveAArch32,
  ArmFull.Functions.HaveAccessFlagUpdateForTableExt,
  ArmFull.Functions.HaveDoubleLock,
  ArmFull.Functions.HaveFeatHBC,
  ArmFull.Functions.HaveHPMDExt,
  ArmFull.Functions.HaveNoSecurePMUDisableOverride,
  ArmFull.Functions.HavePACQARMA3Generic,
  ArmFull.Functions.HaveSBExt,
  ArmFull.Functions.HaveSVE2PMULL128,
  ArmFull.Functions.HaveTWEDExt,
  ArmFull.Functions.IRQPending,
  ArmFull.Functions.PACMult,
  ArmFull.Functions.ResetExternalDebugRegisters,
  ArmFull.Functions.Shift_C,
  ArmFull.Functions.UnsignedRSqrtEstimate,
  ArmFull.Functions.__UNKNOWN_SDFType,
  ArmFull.Functions.__set_MPAM3_EL3,
  ArmFull.Functions.undefined_PhysMemRetStatus
]
