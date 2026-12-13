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
  ArmFull.Functions.AArch64_EncodeAsyncErrorSyndrome,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegRead_6fb8f8a119c2917d,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_c76c398d7598cd2b,
  ArmFull.Functions.ConstrainUnpredictable,
  ArmFull.Functions.FAR_set,
  ArmFull.Functions.Have56BitVAExt,
  ArmFull.Functions.HaveBRBExt,
  ArmFull.Functions.HaveEnhancedPAC,
  ArmFull.Functions.HaveFeatLS64_V,
  ArmFull.Functions.HaveLSE128,
  ArmFull.Functions.HaveSHA1Ext,
  ArmFull.Functions.HaveSVE2SHA3,
  ArmFull.Functions.HaveTrapLoadStoreMultipleDeviceExt,
  ArmFull.Functions.ImpDefBits,
  ArmFull.Functions.Prefetch,
  ArmFull.Functions.SPESampleAddOpOther,
  ArmFull.Functions.VirtualIRQPending,
  ArmFull.Functions.__set_PMCR_EL0,
  ArmFull.Functions.undefined_MemoryAttributes,
  ArmFull.Functions.AArch64_SettingDirtyStatePermitted,
  ArmFull.Functions.AMEVCNTVOFF0_EL2_SysRegWrite_4c087411a832c41e,
  ArmFull.Functions.DFAR_S_read,
  ArmFull.Functions.ESR_set,
  ArmFull.Functions.Have16bitVMID,
  ArmFull.Functions.Have52BitPAExt,
  ArmFull.Functions.HaveAArch64,
  ArmFull.Functions.HaveCRCExt,
  ArmFull.Functions.HaveFGTExt,
  ArmFull.Functions.HaveFeatSCTLR2,
  ArmFull.Functions.HaveMTE2Ext,
  ArmFull.Functions.HaveS1PIExt,
  ArmFull.Functions.HaveSVE,
  ArmFull.Functions.HaveSysInstr128,
  ArmFull.Functions.ICH_AP1R_SysRegRead32_893d03c9b3bc367a,
  ArmFull.Functions.MemSetParametersIllformedM,
  ArmFull.Functions.ReportErrorAsUEU,
  ArmFull.Functions.SatQ,
  ArmFull.Functions.TLBIPRange,
  ArmFull.Functions.__IMPDEF_bit,
  ArmFull.Functions.__set_CNTP_CTL_NS,
  ArmFull.Functions.undefined_FullAddress
]
