module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P02
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P02
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P04
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08

/-! SummaryAuto summaries: 28 functions at call-depth level 4, about 9 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_TLBContextEL30,
  ArmFull.Functions.ACTLR_EL3_SysRegRead_c20b5bca7bc57751,
  ArmFull.Functions.AMAIR2_EL3_SysRegRead_3e5d4dd4506a8fae,
  ArmFull.Functions.C27bMAIR,
  ArmFull.Functions.CurrentInstrSet,
  ArmFull.Functions.DSPSR_EL0_SysRegRead_e92e924519c42368,
  ArmFull.Functions.ELStateUsingAArch32,
  ArmFull.Functions.GCSCR_EL3_SysRegWrite_7d39fd6ab827245b,
  ArmFull.Functions.GPTBR_EL3_SysRegWrite_6f7a8066a1cb6176,
  ArmFull.Functions.ImplementedSVEVectorLength,
  ArmFull.Functions.MDCR_EL3_SysRegRead_fa75e32e1a0e4d27,
  ArmFull.Functions.MPAM3_EL3_SysRegRead_2770962b9f8f46c1,
  ArmFull.Functions.PAN_SysRegWrite_2264c0f921011765,
  ArmFull.Functions.POR_EL3_SysRegWrite_09c8bd91786b4cc2,
  ArmFull.Functions.SCR_EL3_SysRegRead_b8dcdb7a98ef0967,
  ArmFull.Functions.SCTLR_EL3_SysRegRead_6ae2b7096922ae74,
  ArmFull.Functions.SPMACCESSR_EL3_SysRegRead_04a853a73f22109c,
  ArmFull.Functions.SPSel_SysRegRead_40cc9773567bb9cf,
  ArmFull.Functions.SSBS_SysRegWrite_9913e9eaee3498e8,
  ArmFull.Functions.TFSR_EL3_SysRegRead_8cd0ca2e5d9daf2c,
  ArmFull.Functions.TPIDR_EL3_SysRegRead_165fa3219105298e,
  ArmFull.Functions.VBAR_EL3_SysRegWrite_a4ea3bd6f4a6393d,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_immediate,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_smin_reg,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_unary_ctz,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_setf,
  ArmFull.Functions.getNumCtxBreakpoints
]
