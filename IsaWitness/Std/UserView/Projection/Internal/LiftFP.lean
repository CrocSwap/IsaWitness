/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Projection.Internal.StepLift
public import IsaWitness.Std.Forms.ScalarFP.Witness

@[expose] public section

/-! The scalar floating-point forms (burn-3, `Forms.ScalarFP`) are liftable under `v1Profile`, so
`witness_projStep` applies to their bundles. Negative control: not liftable against the bare view. -/
open IsaWitness.Std.Forms.ScalarFP
namespace IsaWitness.Std.UserView.LiftFP

theorem fadd_liftable : liftable v1Profile Fadd.spec Fadd.effects = true := by decide +kernel
theorem fsub_liftable : liftable v1Profile Fsub.spec Fsub.effects = true := by decide +kernel
theorem fmul_liftable : liftable v1Profile Fmul.spec Fmul.effects = true := by decide +kernel
theorem fdiv_liftable : liftable v1Profile Fdiv.spec Fdiv.effects = true := by decide +kernel
theorem fmadd_liftable : liftable v1Profile Fmadd.spec Fmadd.effects = true := by decide +kernel
theorem fadd_not_liftable_bare : liftable ⟨[], [], []⟩ Fadd.spec Fadd.effects = false := by decide +kernel

end IsaWitness.Std.UserView.LiftFP
