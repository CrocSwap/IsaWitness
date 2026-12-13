module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10

/-! SummaryAuto summaries: 21 functions at call-depth level 3, about 9 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-3 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_S1TTWParamsEL2,
  ArmFull.Functions.AArch64_LeafBase,
  ArmFull.Functions.AArch64_S1OverlayPermissions,
  ArmFull.Functions.AArch64_TLBContextEL2,
  ArmFull.Functions.AArch64_TLBContextEL3,
  ArmFull.Functions.AArch64_TLBI_ASID,
  ArmFull.Functions.AArch64_TTEntryAddress,
  ArmFull.Functions.C27cEnsureDebugConfig,
  ArmFull.Functions.ELR_read__1,
  ArmFull.Functions.EncodeVARange,
  ArmFull.Functions.GPIValid,
  ArmFull.Functions.InStreamingMode,
  ArmFull.Functions.PhysMemTagWrite,
  ArmFull.Functions.S2MemTagType,
  ArmFull.Functions.StageOA,
  ArmFull.Functions.X_set,
  ArmFull.Functions.__set_MPAM2_EL2,
  ArmFull.Functions.decode_aarch32_instrs_ISB_A1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_SEVL_A1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_UDF_A1enc_A_txt,
  ArmFull.Functions.undefined_CacheRecord
]
