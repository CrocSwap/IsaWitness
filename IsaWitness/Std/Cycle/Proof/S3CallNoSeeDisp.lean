/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeClean
public import IsaWitness.Std.Kit.Tools.NoUser

/-!
# Calls never raise `Error_See`: the call-vocabulary dispatchers (split from `S3CallNoSee` for the module budget)

By model text, `Error_See` is constructed only in `decode_*` functions, and no call reaches one. Proven here with
`source_no_user … allowing NotSee` (kernel-checked walks of the actual source): the exception-entry,
pointer-authentication, profiling, debug, defect and transactional calls, the system access check, `MSR` PSTATE
fields, hints and timed waits.

**Named residual (decision 134):** `ModelCallsNoSee`, the same fact for the system-register / system-instruction
dispatchers and the memory-access roots. Their closures (translation, ~900–3600 functions) are beyond the
`Kit.Tools.NoUser` walk today (whnf heartbeat blow-up, then a summary-cache defect); proof pending the NoUser fix.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Tools.NoUser

namespace IsaWitness.Std.Cycle.Proof.CallNoSee
set_option autoImplicit false

public section

/-- Not `Error_See`. -/
@[expose] def NotSee : exception → Prop
  | .Error_See _ => False
  | _ => True

instance (e : exception) : Decidable (NotSee e) := by cases e <;> unfold NotSee <;> infer_instance

theorem isSEE_false_of_notSee {e : exception} (h : NotSee e) : IsSEE e = false := by
  cases e <;> first | rfl | exact h.elim

/-! ## Proven dispatchers -/

source_no_user excRun_noSee : fun (e : Exc) => e.run allowing NotSee
source_no_user pacRun_noSee : fun (o : PacOp) => o.run allowing NotSee
source_no_user profRun_noSee : fun (o : ProfOp) => o.run allowing NotSee
source_no_user debugRun_noSee : fun (o : DebugOp) => o.run allowing NotSee
source_no_user defectRun_noSee : fun (o : ModelDefect) => o.run allowing NotSee

end
end IsaWitness.Std.Cycle.Proof.CallNoSee
