/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std

omit hMF in
/-- The L1 status per class before installing the downstream proof providers. -/
def CallClass.l1Unstaged : CallClass → L1Status
  | .memory => .pending
  | .exceptionEntry => .pending
  | .event => .proved EventCallsOnlyLog eventCallsOnlyLog
  | .opaqueSys => .noContent
  | .profiling => .pending
  | .pointerAuth => .noContent
  | .query => .noContent
  | .modelDefect => .finding
  | .userSys => .noContent
  | .debug | .transaction => .pending

end IsaWitness.Std
