module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P14
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P05
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P14

/-! SummaryAuto summaries: 21 functions at call-depth level 4, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.A32ExpandImm,
  ArmFull.Functions.ACTLR_EL3_SysRegWrite_32865ae0e6068940,
  ArmFull.Functions.BranchToAddr,
  ArmFull.Functions.ESR_EL3_SysRegRead_ba1b08f3b6ea1fa7,
  ArmFull.Functions.GPCCR_EL3_SysRegRead_709f878e2648a87d,
  ArmFull.Functions.ICC_SRE_EL3_SysRegRead_7a177b6c72e9cd7e,
  ArmFull.Functions.ImpDefBool,
  ArmFull.Functions.IsHighestEL,
  ArmFull.Functions.NZCV_SysRegWrite_a24ec14709a57410,
  ArmFull.Functions.NumContextAwareBreakpointsImplemented,
  ArmFull.Functions.PAN_SysRegRead_ffa7ce033244778f,
  ArmFull.Functions.PAN_SysRegWrite_2264c0f921011765,
  ArmFull.Functions.PM_SysRegWrite_b080c52627d6ad22,
  ArmFull.Functions.S2CombineS1MemAttrs,
  ArmFull.Functions.SCTLR2_EL3_SysRegWrite_78fc138b1a53fb7d,
  ArmFull.Functions.SP_EL2_SysRegRead_d604bd0fb0757c08,
  ArmFull.Functions.TCO_SysRegRead_fec6636824256193,
  ArmFull.Functions.TLBI_RPAOS_SysOpsWrite_a15697b49d6ed58f,
  ArmFull.Functions.__IMPDEF_MemoryAttributes,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_smax_imm,
  ArmFull.Functions.execute_aarch64_instrs_integer_conditional_compare_immediate
]
