module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01

/-! SummaryAuto summaries: 18 functions at call-depth level 10, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-10 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_GeneralExceptionsToAArch64,
  ArmFull.Functions.AArch32_GetNumEventCountersAccessible,
  ArmFull.Functions.AArch64_CheckNVCondsIfCurrentEL,
  ArmFull.Functions.AArch64_IsUnprivAccessPriv,
  ArmFull.Functions.AArch64_S1ApplyTablePerms,
  ArmFull.Functions.AArch64_isPARFormatD128,
  ArmFull.Functions.CurrentEL_SysRegRead_94be544516d41cc8,
  ArmFull.Functions.ELIsInHost,
  ArmFull.Functions.ExtAbortToA64,
  ArmFull.Functions.InterruptPending,
  ArmFull.Functions.IsSCTLR2EL2Enabled,
  ArmFull.Functions.IsTMEEnabled,
  ArmFull.Functions.ProfilingBufferEnabled,
  ArmFull.Functions.SelfHostedExtendedBPWPEnabled,
  ArmFull.Functions.VDISR_EL2_SysRegRead_07ff39acd959bbaf,
  ArmFull.Functions.VMID_read,
  ArmFull.Functions.execute_aarch32_instrs_DMB_Op_A_txt,
  ArmFull.Functions.getMPAM_PMG
]
