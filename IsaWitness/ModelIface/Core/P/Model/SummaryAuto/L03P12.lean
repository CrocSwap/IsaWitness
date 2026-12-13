module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P01
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
public import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L01P19
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P01
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P07
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P08
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P09
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P10
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P11
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P13
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P14
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P15
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P16
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P17
import IsaWitness.ModelIface.Core.P.Model.SummaryAuto.L02P18

/-! SummaryAuto summaries: 18 functions at call-depth level 3, about 8 A725-s estimated
(D813 chain cut). Re-chunked from the planner's S01-S06 modules by rechunk.py. A level-3 function
calls monadic SummaryAuto functions of lower levels only; this piece imports the pieces holding
its functions' monadic callees. -/

@[expose] public noncomputable section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen_slice [
  ArmFull.Functions.AArch32_DTLBI_VA,
  ArmFull.Functions.AArch64_MAIRAttr,
  ArmFull.Functions.AArch64_NextTableBase,
  ArmFull.Functions.AArch64_S1HasAlignmentFault,
  ArmFull.Functions.AArch64_S2ComputePermissions,
  ArmFull.Functions.AArch64_TLBIP_IPAS2,
  ArmFull.Functions.AArch64_TLBIP_RVAA,
  ArmFull.Functions.AArch64_TLBI_ALL,
  ArmFull.Functions.AArch64_TLBI_RPA,
  ArmFull.Functions.CheckOSUnlockCatch,
  ArmFull.Functions.HasLargeAddress,
  ArmFull.Functions.IsPow2,
  ArmFull.Functions.PhysMemWrite,
  ArmFull.Functions.S2MemTagType,
  ArmFull.Functions.SetPSTATE_SVCR,
  ArmFull.Functions.UsePACIMP,
  ArmFull.Functions.__UNKNOWN_FullAddress,
  ArmFull.Functions.undefined_ExceptionRecord
]
