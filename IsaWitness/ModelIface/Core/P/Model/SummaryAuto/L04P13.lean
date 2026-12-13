module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P06
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P03
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P04
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P12
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P13
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P12
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P18
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P20
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P06
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P03
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L03P04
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
  ArmFull.Functions.AArch64_S2ApplyFWBMemAttrs,
  ArmFull.Functions.AArch64_S2NextWalkStateTable,
  ArmFull.Functions.AFSR1_EL3_SysRegWrite_9124b1facd539906,
  ArmFull.Functions.AMAIR_EL3_SysRegRead_098fd5c15cd15cd8,
  ArmFull.Functions.DecodeGPTGranules,
  ArmFull.Functions.ESR_EL3_SysRegWrite_d8e4dd481971160d,
  ArmFull.Functions.ExceptionSyndrome,
  ArmFull.Functions.GCSCR_EL3_SysRegWrite_7d39fd6ab827245b,
  ArmFull.Functions.MDCR_EL3_SysRegRead_fa75e32e1a0e4d27,
  ArmFull.Functions.MFAR_EL3_SysRegRead_6520d659502d749b,
  ArmFull.Functions.MPAM3_EL3_SysRegWrite_350da3ad09fd23ed,
  ArmFull.Functions.S2DecodeMemAttrs,
  ArmFull.Functions.SCTLR_EL3_SysRegRead_6ae2b7096922ae74,
  ArmFull.Functions.SPSR_read,
  ArmFull.Functions.SPSel_SysRegWrite_0f30d004facde41d,
  ArmFull.Functions.SP_EL2_SysRegWrite_ff905d2134243823,
  ArmFull.Functions.TCO_SysRegWrite_ad1525aaa3fbe60d,
  ArmFull.Functions.TFSR_EL3_SysRegWrite_f3f90e5ae77101da,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_address_pc_rel,
  ArmFull.Functions.execute_aarch64_instrs_integer_bitfield,
  ArmFull.Functions.execute_aarch64_instrs_integer_flags_rmif
]
