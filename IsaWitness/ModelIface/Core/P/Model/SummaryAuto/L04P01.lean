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

/-! SummaryAuto summaries: 27 functions at call-depth level 4, about 9 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.A32ExpandImm,
  ArmFull.Functions.AArch64_S2ApplyFWBMemAttrs,
  ArmFull.Functions.AFSR1_EL3_SysRegRead_bbfc01f9fd46f6c4,
  ArmFull.Functions.AdvSIMDExpandImm,
  ArmFull.Functions.CPTR_EL3_SysRegWrite_3835d83d048c2034,
  ArmFull.Functions.DIT_SysRegWrite_cb82290c1722296d,
  ArmFull.Functions.DecodeGPTGranules,
  ArmFull.Functions.FAR_EL3_SysRegWrite_d150ecea5bb2beb8,
  ArmFull.Functions.GPCCR_EL3_SysRegRead_709f878e2648a87d,
  ArmFull.Functions.ICC_SRE_EL3_SysRegWrite_b650b212ede313fc,
  ArmFull.Functions.MAIR2_EL3_SysRegWrite_47b59b09cadb288b,
  ArmFull.Functions.MECID_RL_A_EL3_SysRegWrite_be910360ddec275a,
  ArmFull.Functions.NZCV_SysRegWrite_a24ec14709a57410,
  ArmFull.Functions.PM_SysRegRead_801ea1615b4051f7,
  ArmFull.Functions.SCXTNUM_EL3_SysRegWrite_5070eac7134cb9ba,
  ArmFull.Functions.SPMROOTCR_EL3_SysRegWrite_0baeba57352c9f52,
  ArmFull.Functions.SP_EL0_SysRegWrite_eb3954d261630177,
  ArmFull.Functions.TCO_SysRegRead_fec6636824256193,
  ArmFull.Functions.TLBI_PAALLOS_SysOpsWrite_b02935bd045e4472,
  ArmFull.Functions.TTBR0_EL3_SysRegWrite_3f52a3edf2b13467,
  ArmFull.Functions.__UNKNOWN_AccessDescriptor,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_div,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_umin_imm,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_rbit,
  ArmFull.Functions.execute_aarch64_instrs_integer_conditional_compare_register,
  ArmFull.Functions.execute_aarch64_instrs_integer_logical_immediate,
  ArmFull.Functions.undefined_TLBRecord
]
