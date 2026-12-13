module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21

/-! SummaryAuto summaries: 34 functions at call-depth level 2, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_S2DirectBasePermissions,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_74ccc6eecceec9f9,
  ArmFull.Functions.ConstrainUnpredictableInteger,
  ArmFull.Functions.HaveAccessFlagUpdateExt,
  ArmFull.Functions.HaveBRBExt,
  ArmFull.Functions.HaveFeatTCR2,
  ArmFull.Functions.HavePMUv3ICNTR,
  ArmFull.Functions.HavePMUv3p4,
  ArmFull.Functions.HaveSVE2p1,
  ArmFull.Functions.Havev8p4Debug,
  ArmFull.Functions.IsAsyncAbort__1,
  ArmFull.Functions.MemCpyParametersIllformedM,
  ArmFull.Functions.Prefetch,
  ArmFull.Functions.Qin_read,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_8025c4d237ad3c30,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9c52ba86b79d6d1b,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_972cb3f0c159a0b7,
  ArmFull.Functions.DBGDSCRext_read,
  ArmFull.Functions.DFAR_S_read,
  ArmFull.Functions.Have52BitPAExt,
  ArmFull.Functions.HaveBTIExt,
  ArmFull.Functions.HaveFlagManipulateExt,
  ArmFull.Functions.HaveHPMDExt,
  ArmFull.Functions.HavePACExt,
  ArmFull.Functions.HaveSMEI16I64,
  ArmFull.Functions.HaveSVE,
  ArmFull.Functions.HaveSVE2AES,
  ArmFull.Functions.IRQPending,
  ArmFull.Functions.LastActive,
  ArmFull.Functions.MAP_vPARTID,
  ArmFull.Functions.ReportedPARAttrs,
  ArmFull.Functions.StandardFPSCRValue,
  ArmFull.Functions.__set_selected_PMEVCNTR,
  ArmFull.Functions.undefined_GPTTLBLine
]
