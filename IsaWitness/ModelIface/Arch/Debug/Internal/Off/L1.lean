/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Profile

public import IsaWitness.ModelIface.Arch.L1.BaseStatus

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std

omit hMF in
/-- The L1 status lookup with the proved profiling entry staged downstream of the schema. -/
def CallClass.l1WithProfiling : CallClass → L1Status
  | .profiling => .proved Debug.ProfileOffStmt Debug.Off.profileOff
  | cls => cls.l1Unstaged

theorem CallClass.l1WithProfiling_profiling :
    CallClass.l1WithProfiling .profiling = .proved Debug.ProfileOffStmt Debug.Off.profileOff := by
  unfold CallClass.l1WithProfiling
  exact Eq.refl _

end IsaWitness.Std
