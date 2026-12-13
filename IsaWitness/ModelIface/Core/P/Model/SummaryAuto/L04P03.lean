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
  ArmFull.Functions.AArch32_SysRegReadCanWriteAPSR,
  ArmFull.Functions.AArch64_WatchpointByteMatch,
  ArmFull.Functions.ALLINT_SysRegRead_ee53c92ec04c7280,
  ArmFull.Functions.BranchToAddr,
  ArmFull.Functions.ConstrainUnpredictableBits,
  ArmFull.Functions.DLR_EL0_SysRegWrite_7614507cf751cf9d,
  ArmFull.Functions.ELR_EL3_SysRegRead_48156757f03c05da,
  ArmFull.Functions.GCSCR_EL3_SysRegRead_f722c361b12a49bd,
  ArmFull.Functions.GPTBR_EL3_SysRegRead_fe0f38a8cd7c60a9,
  ArmFull.Functions.ImplementedSMEVectorLength,
  ArmFull.Functions.MAIR_EL3_SysRegWrite_77100e09b4275a77,
  ArmFull.Functions.MFAR_EL3_SysRegWrite_036c1c3c4a295873,
  ArmFull.Functions.PAN_SysRegRead_ffa7ce033244778f,
  ArmFull.Functions.POR_EL3_SysRegRead_dd4204e711df2c15,
  ArmFull.Functions.SDER32_EL3_SysRegWrite_b1dc0570bf04f2cb,
  ArmFull.Functions.SPSR_read,
  ArmFull.Functions.SP_EL2_SysRegWrite_ff905d2134243823,
  ArmFull.Functions.TCR_EL3_SysRegRead_0d04522059172f43,
  ArmFull.Functions.TLBI_RPALOS_SysOpsWrite_a11d11817d32a6eb,
  ArmFull.Functions.UAO_SysRegRead_4c61cdd9d285c8cc,
  ArmFull.Functions.__set_MPAM1_EL1,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_smax_reg,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_unary_abs,
  ArmFull.Functions.execute_aarch64_instrs_integer_crc,
  ArmFull.Functions.execute_aarch64_instrs_memory_single_general_range
]
