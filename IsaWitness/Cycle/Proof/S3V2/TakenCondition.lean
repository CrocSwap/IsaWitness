/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle
set_option autoImplicit false

/-- What a taken synchronous exception at a call state establishes for `PartTaken`:
the relaxed outcome measured from instruction start `sX`, and the cycle end. -/
def ExcTakenDone (W : Footprint) (sX tE : State) : Prop :=
  ∃ cls, Cycle.ExceptionOutcomeTaken W cls sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t

end IsaWitness.Std.Cycle.Proof
