module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11

/-! SummaryAuto summaries: 20 functions at call-depth level 4, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.ConstrainUnpredictableBits,
  ArmFull.Functions.DC_CIPAPA_SysOpsWrite_bec4067ecaf3ce6b,
  ArmFull.Functions.ELStateUsingAArch32,
  ArmFull.Functions.ExtendReg,
  ArmFull.Functions.FAR_EL3_SysRegWrite_d150ecea5bb2beb8,
  ArmFull.Functions.GCSCR_EL3_SysRegRead_f722c361b12a49bd,
  ArmFull.Functions.ICC_SRE_EL3_SysRegWrite_b650b212ede313fc,
  ArmFull.Functions.MPAM3_EL3_SysRegRead_2770962b9f8f46c1,
  ArmFull.Functions.NZCV_SysRegRead_66dd3f91dc048279,
  ArmFull.Functions.PIR_EL3_SysRegRead_1dc2ca24d5a22e66,
  ArmFull.Functions.SCXTNUM_EL3_SysRegRead_ad99c3bb5365f4d5,
  ArmFull.Functions.SCXTNUM_EL3_SysRegWrite_5070eac7134cb9ba,
  ArmFull.Functions.SDER32_EL3_SysRegWrite_b1dc0570bf04f2cb,
  ArmFull.Functions.SPEResetSampleStorage,
  ArmFull.Functions.SP_EL0_SysRegWrite_eb3954d261630177,
  ArmFull.Functions.TPIDR_EL3_SysRegWrite_ea00df52cbaac80c,
  ArmFull.Functions.VBAR_EL3_SysRegRead_1921cc85b07f3896,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_div,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64,
  ArmFull.Functions.getNumBreakpoints
]
