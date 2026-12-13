module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13

/-! SummaryAuto summaries: 21 functions at call-depth level 4, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.C27bMAIR,
  ArmFull.Functions.DC_CIGDPAPA_SysOpsWrite_04c6858387bf2414,
  ArmFull.Functions.DLR_EL0_SysRegRead_635696e4f590448d,
  ArmFull.Functions.DLR_EL0_SysRegWrite_7614507cf751cf9d,
  ArmFull.Functions.ImplementedSMEVectorLength,
  ArmFull.Functions.PIR_EL3_SysRegWrite_159b4ed98919a7a7,
  ArmFull.Functions.PMUEvent__2,
  ArmFull.Functions.SPMACCESSR_EL3_SysRegWrite_01596d02a5af2d0d,
  ArmFull.Functions.SPMROOTCR_EL3_SysRegWrite_0baeba57352c9f52,
  ArmFull.Functions.SPSR_EL3_SysRegRead_df09fc431da6e372,
  ArmFull.Functions.SSBS_SysRegRead_2e7b32f98c2852d5,
  ArmFull.Functions.SSBS_SysRegWrite_9913e9eaee3498e8,
  ArmFull.Functions.TCR_EL3_SysRegRead_0d04522059172f43,
  ArmFull.Functions.ThisInstrAddr,
  ArmFull.Functions.__UNKNOWN_TTWState,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_carry,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_smin_imm,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_umin_reg,
  ArmFull.Functions.execute_aarch64_instrs_integer_conditional_select,
  ArmFull.Functions.undefined_FaultRecord,
  ArmFull.Functions.undefined_TLBRecord
]
