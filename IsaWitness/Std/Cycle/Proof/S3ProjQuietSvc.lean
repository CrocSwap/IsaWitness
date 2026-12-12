/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ProjQuietRun
public import IsaWitness.Std.Cycle.Proof.S3ViewQuiet
public import IsaWitness.Std.Cycle.Proof.S3SvcProjFrame
import all IsaWitness.Std.Kit.UserView.Liftable.Defs

/-!
# Instance: SVC is `ViewQuiet (entryReadLocs ++ userLocs)` (burn-5)

The SVC program writes only `SEE` (`svc_writes_see`), which overlaps no entry-read or projected location, so
`prog_runOK_projQuiet` applies to it at the census footprint.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem svc_viewQuietP : ∀ c ∈ Forms.System.Svc.spec.cases, ∀ (real : Type) [SailReal real]
    (x : Forms.System.Svc.spec.Fields), (c.prog real x).ViewQuiet (Exception.Iesb.entryReadLocs ++ userLocs) :=
  fun c hc real _ x => viewQuiet_of_writes (by rw [Exception.Iesb.entryReadLocs_eq]; decide +kernel)
    (svc_writes_see c hc real x)

end

end IsaWitness.Std.Cycle.Proof
