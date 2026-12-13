/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Core.PreservesOn.Defs
import IsaWitness.ModelIface.Core.P.Kit.Core.PreservesOn.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame

@[expose] public noncomputable section

/-! Frames transported along equations, and frames under a state premise.

`source_projection_frame` / `source_footprint_frame` frame every path of an action, with no facts
about the state.
When an action dispatches on state that the caller fixes (e.g. a mode-dispatched setter after the
caller wrote the
mode), frame a branch-free `g` instead and transport: `preserves_of_eq` when `f = g` pointwise,
`preservesOn_of_eq_on`
when `f s = g s` only for states satisfying `P`. The equation is the consumer's (proved by `simp`
from its own facts);
the prover core is unchanged. -/

namespace IsaWitness.Std.Kit.Core.ObservationFrame

theorem preserves_of_eq {ε σ α ρ : Type} {project : σ → ρ} {f g : EStateM ε σ α}
    (heq : ∀ state, f state = g state) (hg : Preserves project g) : Preserves project f := by
  intro state
  rw [heq]
  exact hg state

theorem preservesOn_of_eq_on {ε σ α ρ : Type} {P : σ → Prop} {project : σ → ρ} {f g : EStateM ε σ α}
    (heq : ∀ state, P state → f state = g state) (hg : Preserves project g) : PreservesOn P project
        f := by
  intro state hP
  rw [heq state hP]
  exact hg state

theorem Preserves.preservesOn {ε σ α ρ : Type} {P : σ → Prop} {project : σ → ρ} {f : EStateM ε σ α}
    (h : Preserves project f) : PreservesOn P project f :=
  fun state _ => h state

end IsaWitness.Std.Kit.Core.ObservationFrame
