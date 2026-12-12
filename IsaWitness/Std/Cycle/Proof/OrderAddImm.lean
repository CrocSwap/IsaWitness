/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.ErrorOrderAuto
public import IsaWitness.Std.Forms.AddSubImm.Bundle

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem order_addImm : ∀ c ∈ Forms.AddSubImm.Add.witness.spec.cases, ∀ (real : Type) [SailReal real] x,
    ErrorOrder (c.prog real x) := by error_order_cases

end
end IsaWitness.Std.Cycle.Proof

