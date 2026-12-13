module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P14
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P21
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P14

/-! SummaryAuto summaries: 20 functions at call-depth level 4, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_ResetGeneralRegisters,
  ArmFull.Functions.AArch64_WatchpointByteMatch,
  ArmFull.Functions.AFSR0_EL3_SysRegWrite_1c6f9ccfd5716ce3,
  ArmFull.Functions.ComputePAC,
  ArmFull.Functions.FAR_EL3_SysRegRead_5f326570429f53a6,
  ArmFull.Functions.FPDefaultNaN__1,
  ArmFull.Functions.GCSPR_EL3_SysRegWrite_2c3789955c87eb01,
  ArmFull.Functions.GCSReturnValueCheckEnabled,
  ArmFull.Functions.GPTBR_EL3_SysRegRead_fe0f38a8cd7c60a9,
  ArmFull.Functions.ImplementedSVEVectorLength,
  ArmFull.Functions.MAIR2_EL3_SysRegRead_06e8ce86a19999af,
  ArmFull.Functions.MECIDR_EL2_SysRegRead_22d6791638dc141a,
  ArmFull.Functions.POR_EL3_SysRegRead_dd4204e711df2c15,
  ArmFull.Functions.SPMACCESSR_EL3_SysRegRead_04a853a73f22109c,
  ArmFull.Functions.SetResetVector,
  ArmFull.Functions.TTBR0_EL3_SysRegWrite_3f52a3edf2b13467,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_immediate,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_smax_reg,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_umax_imm,
  ArmFull.Functions.execute_aarch64_instrs_integer_crc
]
