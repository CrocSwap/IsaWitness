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

/-! SummaryAuto summaries: 35 functions at call-depth level 2, about 10 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-2 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_RandomTag,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_fab3ea7a2072d326,
  ArmFull.Functions.AddressSupportsLS64,
  ArmFull.Functions.DecodeLDFAttr,
  ArmFull.Functions.FirstActive,
  ArmFull.Functions.HaveCSSC,
  ArmFull.Functions.HaveFJCVTZSExt,
  ArmFull.Functions.HaveFeatTCR2,
  ArmFull.Functions.HaveMTE4Ext,
  ArmFull.Functions.HavePMUv3ICNTR,
  ArmFull.Functions.HaveSME,
  ArmFull.Functions.HaveSecureEL2Ext,
  ArmFull.Functions.Havev8p9Debug,
  ArmFull.Functions.IsSynchronizablePhysicalSErrorPending,
  ArmFull.Functions.ReportedPARShareability,
  ArmFull.Functions.TLBI,
  ArmFull.Functions.__WriteGIC,
  ArmFull.Functions.getCacheID,
  ArmFull.Functions.AArch32_PAROuterAttrs,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_9967025452c01cd2,
  ArmFull.Functions.ActionRequired,
  ArmFull.Functions.DecodePGS,
  ArmFull.Functions.FilterBranchRecord,
  ArmFull.Functions.HaveAtomicExt,
  ArmFull.Functions.HaveEBF16,
  ArmFull.Functions.HaveFeatHPMN0,
  ArmFull.Functions.HaveIESB,
  ArmFull.Functions.HavePACExt,
  ArmFull.Functions.HavePANExt,
  ArmFull.Functions.HaveSHA512Ext,
  ArmFull.Functions.HaveSVEB16B16,
  ArmFull.Functions.HaveVirtHostExt,
  ArmFull.Functions.IsExternalAbortTakenSynchronously,
  ArmFull.Functions.__set_selected_PMEVCNTR,
  ArmFull.Functions.undefined_TLBContext
]
