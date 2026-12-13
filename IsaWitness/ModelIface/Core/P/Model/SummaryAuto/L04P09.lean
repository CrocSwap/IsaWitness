module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P14
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P14

/-! SummaryAuto summaries: 20 functions at call-depth level 4, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_SysRegReadCanWriteAPSR,
  ArmFull.Functions.AMAIR2_EL3_SysRegRead_3e5d4dd4506a8fae,
  ArmFull.Functions.AMAIR2_EL3_SysRegWrite_2519753087e4450a,
  ArmFull.Functions.CNTHCTL_EL2_SysRegWrite_c57f8627acf05dc2,
  ArmFull.Functions.CPTR_EL3_SysRegWrite_3835d83d048c2034,
  ArmFull.Functions.DIT_SysRegRead_80b5d608e76aa495,
  ArmFull.Functions.DIT_SysRegWrite_cb82290c1722296d,
  ArmFull.Functions.DecodeGPTTable,
  ArmFull.Functions.ELR_EL3_SysRegRead_48156757f03c05da,
  ArmFull.Functions.GCSPR_EL3_SysRegRead_3f6b8f8e31fb3882,
  ArmFull.Functions.MECID_RL_A_EL3_SysRegWrite_be910360ddec275a,
  ArmFull.Functions.MPAMisEnabled,
  ArmFull.Functions.SPMROOTCR_EL3_SysRegRead_cc1acadd5685fbb1,
  ArmFull.Functions.VBAR_EL3_SysRegWrite_a4ea3bd6f4a6393d,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_unary_ctz,
  ArmFull.Functions.execute_aarch64_instrs_integer_conditional_compare_register,
  ArmFull.Functions.execute_aarch64_instrs_integer_ins_ext_extract_immediate,
  ArmFull.Functions.execute_aarch64_instrs_memory_single_general_range,
  ArmFull.Functions.getNumWatchpoints
]
