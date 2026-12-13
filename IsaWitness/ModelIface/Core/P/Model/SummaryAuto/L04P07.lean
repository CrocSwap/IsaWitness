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

/-! SummaryAuto summaries: 31 functions at call-depth level 4, about 9 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ResetGeneralRegisters,
  ArmFull.Functions.AFSR0_EL3_SysRegWrite_1c6f9ccfd5716ce3,
  ArmFull.Functions.AMAIR_EL3_SysRegWrite_31ae559cd6a97a1f,
  ArmFull.Functions.CPTR_EL3_SysRegRead_7b3995450955fa38,
  ArmFull.Functions.DIT_SysRegRead_80b5d608e76aa495,
  ArmFull.Functions.DecodeGPTContiguous,
  ArmFull.Functions.EncodeLDFSC,
  ArmFull.Functions.ExceptionSyndrome,
  ArmFull.Functions.ExtendReg,
  ArmFull.Functions.FAR_EL3_SysRegRead_5f326570429f53a6,
  ArmFull.Functions.GCSReturnValueCheckEnabled,
  ArmFull.Functions.ICC_SRE_EL3_SysRegRead_7a177b6c72e9cd7e,
  ArmFull.Functions.MAIR2_EL3_SysRegRead_06e8ce86a19999af,
  ArmFull.Functions.MECID_RL_A_EL3_SysRegRead_50a71cb28bab1988,
  ArmFull.Functions.NZCV_SysRegRead_66dd3f91dc048279,
  ArmFull.Functions.PMUEvent__2,
  ArmFull.Functions.S2DecodeMemAttrs,
  ArmFull.Functions.SCTLR2_EL3_SysRegWrite_78fc138b1a53fb7d,
  ArmFull.Functions.SPEResetSampleStorage,
  ArmFull.Functions.SPSR_set,
  ArmFull.Functions.SSBS_SysRegRead_2e7b32f98c2852d5,
  ArmFull.Functions.TCR_EL3_SysRegWrite_7cd20b115677d482,
  ArmFull.Functions.TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f,
  ArmFull.Functions.UAO_SysRegWrite_3265e241e210a049,
  ArmFull.Functions.VBAR_EL3_SysRegRead_1921cc85b07f3896,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_carry,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_smin_imm,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_unary_cnt,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_rmif,
  ArmFull.Functions.getNumBreakpoints
]
