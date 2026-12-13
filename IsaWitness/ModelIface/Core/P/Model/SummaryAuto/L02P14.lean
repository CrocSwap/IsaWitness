module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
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
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_90b97336851e0b89,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_fab3ea7a2072d326,
  ArmFull.Functions.BFUnpack,
  ArmFull.Functions.Have128BitDescriptorExt,
  ArmFull.Functions.HaveDOTPExt,
  ArmFull.Functions.HaveInt8MatMulExt,
  ArmFull.Functions.HaveS1POExt,
  ArmFull.Functions.HaveSME2p1,
  ArmFull.Functions.HaveStatisticalProfiling,
  ArmFull.Functions.MemCpyDirectionChoice,
  ArmFull.Functions.SPEAddPacketToRecord,
  ArmFull.Functions.TLBI,
  ArmFull.Functions.execute_aarch64_instrs_system_barriers_dmb,
  ArmFull.Functions.undefined_MemoryAttributes,
  ArmFull.Functions.ErrorIsSynchronized,
  ArmFull.Functions.HaveAArch32EL,
  ArmFull.Functions.HaveAccessFlagUpdateForTableExt,
  ArmFull.Functions.HaveCRCExt,
  ArmFull.Functions.HaveDITExt,
  ArmFull.Functions.HaveGCS,
  ArmFull.Functions.HaveMPAMv0p1Ext,
  ArmFull.Functions.HaveMTEPermExt,
  ArmFull.Functions.HaveSVEB16B16,
  ArmFull.Functions.HaveStage2MemAttrControl,
  ArmFull.Functions.HaveSysInstr128,
  ArmFull.Functions.ICH_AP0R_SysRegRead32_fa5d134ae7836c23,
  ArmFull.Functions.ICH_AP0R_SysRegWrite32_e8bf01c9f2e53161,
  ArmFull.Functions.IsExternalSyncAbort__1,
  ArmFull.Functions.PACMult,
  ArmFull.Functions.Q_read,
  ArmFull.Functions.__UNKNOWN_SDFType,
  ArmFull.Functions.__get_selected_PMEVTYPER,
  ArmFull.Functions.__set_MPAM3_EL3,
  ArmFull.Functions.execute_aarch32_instrs_SSBB_Op_A_txt
]
