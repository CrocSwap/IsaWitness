module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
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
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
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
  ArmFull.Functions.AArch32_ReportedOuterAttrs,
  ArmFull.Functions.AArch64_EncodeSyncErrorSyndrome,
  ArmFull.Functions.AArch64_S2IndirectBasePermissions,
  ArmFull.Functions.GetNreg,
  ArmFull.Functions.Have52BitIPAAndPASpaceExt,
  ArmFull.Functions.HaveDoubleFaultExt,
  ArmFull.Functions.HaveGTGExt,
  ArmFull.Functions.HaveLSE128,
  ArmFull.Functions.HaveS2POExt,
  ArmFull.Functions.HaveSSBSExt,
  ArmFull.Functions.HaveStatisticalProfilingv1p1,
  ArmFull.Functions.IsExternalAbort__1,
  ArmFull.Functions.LastActiveElement,
  ArmFull.Functions.UnsignedRecipEstimate,
  ArmFull.Functions.execute_aarch32_instrs_ISB_Op_A_txt,
  ArmFull.Functions.undefined_MPAMinfo,
  ArmFull.Functions.AArch32_HaveHPDExt,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9967025452c01cd2,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_16f386a96bc6f4d5,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e,
  ArmFull.Functions.DecodeImmShift,
  ArmFull.Functions.DecodePGS,
  ArmFull.Functions.HaveDirtyBitModifierExt,
  ArmFull.Functions.HaveEBF16,
  ArmFull.Functions.HaveMTE2Ext,
  ArmFull.Functions.HaveMTECanonicalTagCheckingExt,
  ArmFull.Functions.HaveNV2Ext,
  ArmFull.Functions.HaveStatisticalProfilingv1p2,
  ArmFull.Functions.HaveVirtHostExt,
  ArmFull.Functions.ICH_AP1R_SysRegRead32_893d03c9b3bc367a,
  ArmFull.Functions.IsExternalAbortTakenSynchronously,
  ArmFull.Functions.__get_DBGOSDLR,
  ArmFull.Functions.__set_CNTV_CTL,
  ArmFull.Functions.execute_aarch64_instrs_system_barriers_sb
]
