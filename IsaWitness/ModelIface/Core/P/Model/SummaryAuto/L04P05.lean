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

/-! SummaryAuto summaries: 28 functions at call-depth level 4, about 9 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-4 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg4,
  ArmFull.Functions.ACTLR_EL3_SysRegWrite_32865ae0e6068940,
  ArmFull.Functions.AMAIR2_EL3_SysRegWrite_2519753087e4450a,
  ArmFull.Functions.CNTHCTL_EL2_SysRegRead_c39dc9ffb55dc488,
  ArmFull.Functions.DC_CIGDPAPA_SysOpsWrite_04c6858387bf2414,
  ArmFull.Functions.DSPSR_EL0_SysRegWrite_2829d14e4c67df55,
  ArmFull.Functions.ESR_EL3_SysRegRead_ba1b08f3b6ea1fa7,
  ArmFull.Functions.GCSPR_EL3_SysRegRead_3f6b8f8e31fb3882,
  ArmFull.Functions.GPTTLBLookup,
  ArmFull.Functions.InitFeatureImpl,
  ArmFull.Functions.MDCR_EL3_SysRegWrite_83616ee112453f2c,
  ArmFull.Functions.MPAM3_EL3_SysRegWrite_350da3ad09fd23ed,
  ArmFull.Functions.PIR_EL3_SysRegRead_1dc2ca24d5a22e66,
  ArmFull.Functions.PhysicalOffsetIsValid,
  ArmFull.Functions.SCR_EL3_SysRegWrite_b664c319973b52d6,
  ArmFull.Functions.SCTLR_EL3_SysRegWrite_5a24dde2d7f68746,
  ArmFull.Functions.SPMACCESSR_EL3_SysRegWrite_01596d02a5af2d0d,
  ArmFull.Functions.SPSel_SysRegWrite_0f30d004facde41d,
  ArmFull.Functions.SetResetVector,
  ArmFull.Functions.TFSR_EL3_SysRegWrite_f3f90e5ae77101da,
  ArmFull.Functions.TPIDR_EL3_SysRegWrite_ea00df52cbaac80c,
  ArmFull.Functions.WalkMemAttrs,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_address_pc_rel,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_max_min_umax_imm,
  ArmFull.Functions.execute_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress,
  ArmFull.Functions.execute_aarch64_instrs_integer_bitfield,
  ArmFull.Functions.execute_aarch64_instrs_integer_ins_ext_extract_immediate,
  ArmFull.Functions.getNumWatchpoints
]
