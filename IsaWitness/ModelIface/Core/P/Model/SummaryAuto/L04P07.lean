module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12

/-! SummaryAuto summaries: 13 functions at call-depth level 4, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ExceptionClass,
  ArmFull.Functions.AFSR1_EL3_SysRegRead_bbfc01f9fd46f6c4,
  ArmFull.Functions.AMAIR_EL3_SysRegWrite_31ae559cd6a97a1f,
  ArmFull.Functions.DSPSR_EL0_SysRegWrite_2829d14e4c67df55,
  ArmFull.Functions.MAIR_EL3_SysRegWrite_77100e09b4275a77,
  ArmFull.Functions.MECID_RL_A_EL3_SysRegRead_50a71cb28bab1988,
  ArmFull.Functions.POR_EL3_SysRegWrite_09c8bd91786b4cc2,
  ArmFull.Functions.SCTLR2_EL3_SysRegRead_87ae87d52be38631,
  ArmFull.Functions.TLBI_PAALL_SysOpsWrite_30c81768c02bd90b,
  ArmFull.Functions.TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_smin_reg,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_umin_imm,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_unary_abs
]
