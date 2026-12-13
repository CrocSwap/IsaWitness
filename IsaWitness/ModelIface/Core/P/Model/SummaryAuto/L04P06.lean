module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12

/-! SummaryAuto summaries: 9 functions at call-depth level 4, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.ACTLR_EL3_SysRegRead_c20b5bca7bc57751,
  ArmFull.Functions.SCTLR_EL3_SysRegWrite_5a24dde2d7f68746,
  ArmFull.Functions.TCR_EL3_SysRegWrite_7cd20b115677d482,
  ArmFull.Functions.TFSR_EL3_SysRegRead_8cd0ca2e5d9daf2c,
  ArmFull.Functions.TLBIRange,
  ArmFull.Functions.TTBR0_EL3_SysRegRead_b3013f97ed37beea,
  ArmFull.Functions.UAO_SysRegRead_4c61cdd9d285c8cc,
  ArmFull.Functions.__UNKNOWN_AccessDescriptor,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_umax_reg
]
