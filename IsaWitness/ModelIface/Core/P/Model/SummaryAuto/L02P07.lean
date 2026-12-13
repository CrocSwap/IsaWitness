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

/-! SummaryAuto summaries: 39 functions at call-depth level 2, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_ReportedOuterAttrs,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_32a7e4332477435d,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_a45d1ca97a349f4b,
  ArmFull.Functions.ConstPACField,
  ArmFull.Functions.ErrorIsContained,
  ArmFull.Functions.HaveAltFP,
  ArmFull.Functions.HaveE0PDExt,
  ArmFull.Functions.HaveFeatHCX,
  ArmFull.Functions.HaveIDSExt,
  ArmFull.Functions.HaveS2POExt,
  ArmFull.Functions.HaveSVE2BitPerm,
  ArmFull.Functions.HaveTME,
  ArmFull.Functions.ICH_AP1R_SysRegWrite32_9d0709acdf26e0db,
  ArmFull.Functions.NoneActive,
  ArmFull.Functions.SPEAddPacketToRecord,
  ArmFull.Functions.VBAR_read,
  ArmFull.Functions.__set_PMCR,
  ArmFull.Functions.undefined_MPAMinfo,
  ArmFull.Functions.AArch64_S2OverlayPermissions,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_31c0cdbd9c1a5aa3,
  ArmFull.Functions.DBGDSCRext_write,
  ArmFull.Functions.ELR_read,
  ArmFull.Functions.Halted,
  ArmFull.Functions.HaveDirtyBitModifierExt,
  ArmFull.Functions.HaveFeatABLE,
  ArmFull.Functions.HaveFlagManipulateExt,
  ArmFull.Functions.HaveMTEPermExt,
  ArmFull.Functions.HaveRASv2Ext,
  ArmFull.Functions.HaveSMEI16I64,
  ArmFull.Functions.HaveStatisticalProfilingv1p2,
  ArmFull.Functions.ICH_AP1R_SysRegRead32_19b0a11aa0aeb1f4,
  ArmFull.Functions.MatMulAdd,
  ArmFull.Functions.MemCpyZeroSizeCheck,
  ArmFull.Functions.ReportErrorAsUC,
  ArmFull.Functions.S_read,
  ArmFull.Functions.T32ExpandImm_C,
  ArmFull.Functions.Vpart_read,
  ArmFull.Functions.__get_selected_PMEVTYPER,
  ArmFull.Functions.set_R_bits
]
