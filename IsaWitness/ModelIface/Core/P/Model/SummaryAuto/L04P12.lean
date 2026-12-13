module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13

/-! SummaryAuto summaries: 21 functions at call-depth level 4, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AFSR0_EL3_SysRegRead_2d1994fbdbde12d8,
  ArmFull.Functions.BranchEncCycleCount,
  ArmFull.Functions.CNTHCTL_EL2_SysRegRead_c39dc9ffb55dc488,
  ArmFull.Functions.CPTR_EL3_SysRegRead_7b3995450955fa38,
  ArmFull.Functions.GetPSRFromPSTATE,
  ArmFull.Functions.MAIR2_EL3_SysRegWrite_47b59b09cadb288b,
  ArmFull.Functions.MAIR_EL3_SysRegRead_3a3602f6f0c9e03f,
  ArmFull.Functions.MFAR_EL3_SysRegWrite_036c1c3c4a295873,
  ArmFull.Functions.PM_SysRegRead_801ea1615b4051f7,
  ArmFull.Functions.SCR_EL3_SysRegRead_b8dcdb7a98ef0967,
  ArmFull.Functions.SCR_EL3_SysRegWrite_b664c319973b52d6,
  ArmFull.Functions.SDER32_EL3_SysRegRead_e8c9baf258d1c833,
  ArmFull.Functions.SPSR_set,
  ArmFull.Functions.SPSel_SysRegRead_40cc9773567bb9cf,
  ArmFull.Functions.UAO_SysRegWrite_3265e241e210a049,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_cnt,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_rbit,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_rev,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_unary_cnt,
  ArmFull.Functions.execute_aarch64_instrs_integer_tags_mcinserttagmask
]
