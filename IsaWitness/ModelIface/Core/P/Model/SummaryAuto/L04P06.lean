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
  ArmFull.Functions.AArch64_ExceptionClass,
  ArmFull.Functions.AFSR0_EL3_SysRegRead_2d1994fbdbde12d8,
  ArmFull.Functions.AMAIR_EL3_SysRegRead_098fd5c15cd15cd8,
  ArmFull.Functions.CNTHCTL_EL2_SysRegWrite_c57f8627acf05dc2,
  ArmFull.Functions.DC_CIPAPA_SysOpsWrite_bec4067ecaf3ce6b,
  ArmFull.Functions.DecodeGPTBlock,
  ArmFull.Functions.ESR_EL3_SysRegWrite_d8e4dd481971160d,
  ArmFull.Functions.GCSPR_EL3_SysRegWrite_2c3789955c87eb01,
  ArmFull.Functions.GetPSRFromPSTATE,
  ArmFull.Functions.IsHighestEL,
  ArmFull.Functions.MECIDR_EL2_SysRegRead_22d6791638dc141a,
  ArmFull.Functions.MPAMisEnabled,
  ArmFull.Functions.PIR_EL3_SysRegWrite_159b4ed98919a7a7,
  ArmFull.Functions.S2CombineS1MemAttrs,
  ArmFull.Functions.SCTLR2_EL3_SysRegRead_87ae87d52be38631,
  ArmFull.Functions.SCXTNUM_EL3_SysRegRead_ad99c3bb5365f4d5,
  ArmFull.Functions.SPMROOTCR_EL3_SysRegRead_cc1acadd5685fbb1,
  ArmFull.Functions.SP_EL0_SysRegRead_83d763503fa7e549,
  ArmFull.Functions.ShiftReg,
  ArmFull.Functions.TLBIRange,
  ArmFull.Functions.TTBR0_EL3_SysRegRead_b3013f97ed37beea,
  ArmFull.Functions.__IMPDEF_MemoryAttributes,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_cnt,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_umax_reg,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags
  ,
  ArmFull.Functions.execute_aarch64_instrs_integer_conditional_compare_immediate,
  ArmFull.Functions.execute_aarch64_instrs_integer_ins_ext_insert_movewide,
  ArmFull.Functions.undefined_FaultRecord
]
