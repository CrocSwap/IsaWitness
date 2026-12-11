/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Base.Schema

public section

namespace IsaWitness.Std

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
