module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P15
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L04P15

/-! SummaryAuto summaries: 36 functions at call-depth level 5, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-5 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_CommonFaultStatus,
  ArmFull.Functions.AArch32_PARFaultStatusLD,
  ArmFull.Functions.AArch64_PARFaultStatus,
  ArmFull.Functions.AArch64_S2InitialTTWState,
  ArmFull.Functions.AArch64_S2NextWalkStateLeaf,
  ArmFull.Functions.AArch64_SS2InitialTTWState,
  ArmFull.Functions.AArch64_TLBI_RIPAS2,
  ArmFull.Functions.AArch64_TLBI_RVA,
  ArmFull.Functions.AArch64_TLBI_RVAA,
  ArmFull.Functions.AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21,
  ArmFull.Functions.AMCNTENSET0_EL0_SysRegWrite_b4e12b5dd3b0738a,
  ArmFull.Functions.AMCR_EL0_SysRegWrite_6a9019dd97aa8af1,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_2cb2cddc132a8d44,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_44cf3260f4372341,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_5139d9a03c76c81b,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_6bd5d306c662d714,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_909b4a89534d73e1,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_fe71412c61f10c5a,
  ArmFull.Functions.DebugWriteFault,
  ArmFull.Functions.InITBlock,
  ArmFull.Functions.NoFault__1,
  ArmFull.Functions.RMR_EL1_SysRegRead_9adb359c4ff7cc32,
  ArmFull.Functions.RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6,
  ArmFull.Functions.RVBAR_EL1_SysRegRead_c839c12def98ebc4,
  ArmFull.Functions.RVBAR_EL3_SysRegRead_d57b9abefb0ea569,
  ArmFull.Functions.SelectInstrSet,
  ArmFull.Functions.UsePrimarySpaceEL2,
  ArmFull.Functions.__IMPDEF_boolean,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
  ArmFull.Functions.execute_aarch64_instrs_integer_shift_variable,
  ArmFull.Functions.undefined_AddressDescriptor,
  ArmFull.Functions.undefined_TLBLine
]
