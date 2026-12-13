module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P02
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L05P02

/-! SummaryAuto summaries: 15 functions at call-depth level 6, about 4 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-6 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_017c244c296ed80f,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_7e132038a6af9b7c,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_be5c5b889ae5d0cb,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_f55a7574a9b217fe,
  ArmFull.Functions.CreateAddressDescriptor,
  ArmFull.Functions.DebugWriteExternalAbort,
  ArmFull.Functions.IsSErrorEdgeTriggered,
  ArmFull.Functions.NonSecureOnlyImplementation,
  ArmFull.Functions.__IMPDEF_integer,
  ArmFull.Functions.__get_FPSCR,
  ArmFull.Functions.__get_PMSEVFR_EL1,
  ArmFull.Functions.__get_SCTLR_S,
  ArmFull.Functions.__set_PMSSCR_EL1,
  ArmFull.Functions.decode_aarch32_instrs_CSDB_T1enc_A_txt,
  ArmFull.Functions.decode_aarch32_instrs_TSB_T1enc_A_txt
]
