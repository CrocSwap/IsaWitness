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
  ArmFull.Functions.AArch32_DefaultTEXDecode,
  ArmFull.Functions.AArch64_PARFaultStatus,
  ArmFull.Functions.AArch64_S2NextWalkStateLeaf,
  ArmFull.Functions.AArch64_TLBI_RIPAS2,
  ArmFull.Functions.AArch64_TLBI_RVAA,
  ArmFull.Functions.AMCNTENCLR1_EL0_SysRegWrite_c63fb61a666d3a21,
  ArmFull.Functions.AMCNTENSET1_EL0_SysRegWrite_a3bee0219e2d4b9e,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_57776cdcd88bec7e,
  ArmFull.Functions.AMEVCNTR0_EL0_SysRegWrite_ca5a4224a458ea03,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_2bb86c4004ef9258,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_3743486d55da4508,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_4a152435dd65137a,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_59bacd045e260141,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_887d0ce81624d210,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_9193b8497c20a5ba,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_d8f3e0edb71c094d,
  ArmFull.Functions.AMEVCNTR1_EL0_SysRegWrite_f1dd22a5ecbcbc6b,
  ArmFull.Functions.AlignmentFault,
  ArmFull.Functions.DebugWriteFault,
  ArmFull.Functions.GetTimestamp,
  ArmFull.Functions.InITBlock,
  ArmFull.Functions.NoFault__1,
  ArmFull.Functions.RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6,
  ArmFull.Functions.RMR_EL3_SysRegWrite_d2303115883d7964,
  ArmFull.Functions.RVBAR_EL3_SysRegRead_d57b9abefb0ea569,
  ArmFull.Functions.SPSRWriteByInstr,
  ArmFull.Functions.UsePrimarySpaceEL2,
  ArmFull.Functions.__UNKNOWN_FaultRecord,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
  ArmFull.Functions.execute_aarch64_instrs_integer_shift_variable,
  ArmFull.Functions.undefined_TLBLine
]
