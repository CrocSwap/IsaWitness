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

/-! SummaryAuto summaries: 16 functions at call-depth level 6, about 4 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-6 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_FaultSyndrome,
  ArmFull.Functions.AArch64_S1DirectBasePermissions,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_622d8153064a03a6,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_a9e61442f4e1c8cd,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_ed2615d4120abbd7,
  ArmFull.Functions.CPYFOptionA,
  ArmFull.Functions.DBGDTR_EL0_write,
  ArmFull.Functions.ICInstNeedsTranslation,
  ArmFull.Functions.JOSCR_SysRegWrite32_88e20b8662c98b9c,
  ArmFull.Functions.SPESetDataPhysicalAddress,
  ArmFull.Functions.__get_FPCR,
  ArmFull.Functions.__get_PMCR_EL0,
  ArmFull.Functions.__get_SCTLR_EL1,
  ArmFull.Functions.__set_HSCTLR,
  ArmFull.Functions.__set_SCTLR_NS,
  ArmFull.Functions.decode_aarch32_instrs_SETPAN_T1enc_A_txt
]
