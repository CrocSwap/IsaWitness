module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L09P01

/-! SummaryAuto summaries: 17 functions at call-depth level 10, about 7 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-10 function
calls monadic SummaryAuto functions of lower levels only; this piece imports every piece one level
down, whose import closure is all lower levels. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_GenerateDebugExceptionsFrom,
  ArmFull.Functions.AArch32_WriteMode,
  ArmFull.Functions.AArch64_GetNumEventCountersAccessible,
  ArmFull.Functions.AArch64_MaybeZeroRegisterUppers,
  ArmFull.Functions.AArch64_S1Enabled,
  ArmFull.Functions.CheckValidStateMatch,
  ArmFull.Functions.ELFromSPSR,
  ArmFull.Functions.EffectiveMDSELR_EL1_BANK,
  ArmFull.Functions.HiLoPMUOverflow,
  ArmFull.Functions.IsHCRXEL2Enabled,
  ArmFull.Functions.IsTCR2EL2Enabled,
  ArmFull.Functions.MPAMisVirtual,
  ArmFull.Functions.SecurityStateAtEL,
  ArmFull.Functions.UsePrimarySpaceEL10,
  ArmFull.Functions.VDISR_EL2_SysRegWrite_22757a602e967277,
  ArmFull.Functions.__get_ID_AA64ISAR0_EL1,
  ArmFull.Functions.getMPAM_PARTID
]
