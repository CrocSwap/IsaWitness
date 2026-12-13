/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.L1
import IsaWitness.ModelIface.Arch.Memory.Defs.L1
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallPlan
public import IsaWitness.ModelIface.Arch.Memory.Internal.PlanLocality

public import IsaWitness.ModelIface.Arch.L1.BaseStatus

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.Mem.Store
open ArmFull IsaWitness.Std IsaWitness.Std.Translate

/-- The L1 data-memory obligations have kernel-checked providers. -/
theorem memoryL1_holds : MemoryL1 :=
  ⟨singleStore_holds, singleLoad_holds, memSet2_plan_holds, memRead2_plan,
    writeCallPlan_holds, readCallPlan_holds, storeLocality'_holds, storePlanLocality_holds,
    translateMemCongr_holds, planUpd_outside_leaves⟩

omit hMF in
/-- The checked status for the scheduled memory entry of the L1 status table. -/
def memoryL1Status : L1Status := .proved MemoryL1 memoryL1_holds


end IsaWitness.Std.Mem.Store

namespace IsaWitness.Std

omit hMF in
/-- The L1 status lookup with the proved memory entry staged downstream of the schema. -/
def CallClass.l1WithMemory : CallClass → L1Status
  | .memory => Mem.Store.memoryL1Status
  | cls => cls.l1Unstaged

theorem CallClass.l1WithMemory_memory :
    CallClass.l1WithMemory .memory = .proved Mem.Store.MemoryL1 Mem.Store.memoryL1_holds := by
  unfold CallClass.l1WithMemory Mem.Store.memoryL1Status
  exact Eq.refl _

end IsaWitness.Std

