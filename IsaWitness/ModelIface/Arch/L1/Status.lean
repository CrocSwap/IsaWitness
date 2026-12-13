/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.L1
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Memory.Internal.L1

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std

omit hMF in
/-- The current L1 status per call class. Every proved entry carries a downstream theorem. -/
def CallClass.l1 : CallClass → L1Status
  | .memory => CallClass.l1WithMemory .memory
  | .profiling => CallClass.l1WithProfiling .profiling
  | .exceptionEntry => .proved (Exception.Iesb.TakeExceptionObserved Exception.Iesb.entrySub)
      Exception.Iesb.takeException_observed
  | cls => cls.l1Unstaged

theorem CallClass.l1_memory :
    CallClass.l1 .memory = .proved Mem.Store.MemoryL1 Mem.Store.memoryL1_holds := by
  exact CallClass.l1WithMemory_memory

theorem CallClass.l1_profiling :
    CallClass.l1 .profiling = .proved Debug.ProfileOffStmt Debug.Off.profileOff := by
  exact CallClass.l1WithProfiling_profiling

theorem CallClass.l1_exceptionEntry :
    CallClass.l1 .exceptionEntry =
      .proved (Exception.Iesb.TakeExceptionObserved Exception.Iesb.entrySub)
        Exception.Iesb.takeException_observed := by
  unfold CallClass.l1
  rfl

end IsaWitness.Std

