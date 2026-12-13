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

/-! SummaryAuto summaries: 26 functions at call-depth level 4, about 9 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_S1TTWParamsEL30,
  ArmFull.Functions.AArch64_S2NextWalkStateTable,
  ArmFull.Functions.AFSR1_EL3_SysRegWrite_9124b1facd539906,
  ArmFull.Functions.BranchEncCycleCount,
  ArmFull.Functions.ComputePAC,
  ArmFull.Functions.DLR_EL0_SysRegRead_635696e4f590448d,
  ArmFull.Functions.DecodeGPTTable,
  ArmFull.Functions.FPDefaultNaN__1,
  ArmFull.Functions.GPCCR_EL3_SysRegWrite_34a621e690dc851f,
  ArmFull.Functions.ImpDefBool,
  ArmFull.Functions.MAIR_EL3_SysRegRead_3a3602f6f0c9e03f,
  ArmFull.Functions.MFAR_EL3_SysRegRead_6520d659502d749b,
  ArmFull.Functions.NumContextAwareBreakpointsImplemented,
  ArmFull.Functions.PM_SysRegWrite_b080c52627d6ad22,
  ArmFull.Functions.SDER32_EL3_SysRegRead_e8c9baf258d1c833,
  ArmFull.Functions.SPSR_EL3_SysRegRead_df09fc431da6e372,
  ArmFull.Functions.SP_EL2_SysRegRead_d604bd0fb0757c08,
  ArmFull.Functions.TCO_SysRegWrite_ad1525aaa3fbe60d,
  ArmFull.Functions.TLBI_PAALL_SysOpsWrite_30c81768c02bd90b,
  ArmFull.Functions.ThisInstrAddr,
  ArmFull.Functions.__UNKNOWN_TTWState,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_smax_imm,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_umin_reg,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_rev,
  ArmFull.Functions.execute_aarch64_instrs_integer_conditional_select,
  ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcinserttagmask
]
