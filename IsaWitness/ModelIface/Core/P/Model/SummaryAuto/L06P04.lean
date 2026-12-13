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
  ArmFull.Functions.AArch32_AutoGen_ArchitectureReset__seg3,
  ArmFull.Functions.AArch64_ContiguousBitFaults,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_15f530ac1097257c,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_85fbd4e6563d2700,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_c43b886db277fa04,
  ArmFull.Functions.AMEVTYPER1_EL0_SysRegWrite_f744e58350c3c492,
  ArmFull.Functions.CreateFaultyAddressDescriptor,
  ArmFull.Functions.EL3SDDUndefPriority,
  ArmFull.Functions.IsSecureBelowEL3,
  ArmFull.Functions.SETGOptionA,
  ArmFull.Functions.__UNKNOWN_AddressDescriptor,
  ArmFull.Functions.__get_HSCTLR,
  ArmFull.Functions.__get_PMSNEVFR_EL1,
  ArmFull.Functions.__set_FPCR,
  ArmFull.Functions.__set_SCTLR_EL1,
  ArmFull.Functions.decode_aarch32_instrs_PSSBB_T1enc_A_txt
]
