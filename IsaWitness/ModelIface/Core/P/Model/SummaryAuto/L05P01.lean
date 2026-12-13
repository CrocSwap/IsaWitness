module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P07
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P07

/-! SummaryAuto summaries: 31 functions at call-depth level 5, about 5 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-5 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_CommonFaultStatus,
  ArmFull.Functions.AArch32_PARFaultStatusLD,
  ArmFull.Functions.AArch64_S2InitialTTWState,
  ArmFull.Functions.AArch64_SS2InitialTTWState,
  ArmFull.Functions.AArch64_TLBI_RVA,
  ArmFull.Functions.AMCNTENCLR0_EL0_SysRegWrite_87e21241643a862e,
  ArmFull.Functions.AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a,
  ArmFull.Functions.AMCR_EL0_SysRegWrite_6a9019dd97aa8af1,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_a28bd21dde7b55b6,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_df6bb2663cab03ed,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_cef156af264e97db,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_e45e9615b0ec1e8a,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a,
  ArmFull.Functions.CNTFRQ_EL0_SysRegWrite_f59bce36e5e3ca32,
  ArmFull.Functions.ExclusiveFault,
  ArmFull.Functions.ImpDefInt,
  ArmFull.Functions.NoFault,
  ArmFull.Functions.RMR_EL1_SysRegRead_9adb359c4ff7cc32,
  ArmFull.Functions.RMR_EL3_SysRegRead_412ca53e076c7a6e,
  ArmFull.Functions.RVBAR_EL1_SysRegRead_c839c12def98ebc4,
  ArmFull.Functions.S1DecodeMemAttrs,
  ArmFull.Functions.SelectInstrSet,
  ArmFull.Functions.__IMPDEF_boolean,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg,
  ArmFull.Functions.execute_aarch64_instrs_integer_logical_shiftedreg,
  ArmFull.Functions.undefined_AddressDescriptor
]
