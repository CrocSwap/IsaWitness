/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
-- CORE: Generic projection-preservation algebra for every result of a state/error monad.
-- No source operation, machine configuration, success, termination or deployment witness is assumed.
public import Sail

@[expose] public section
namespace IsaWitness.Std.Kit.Core.ObservationFrame
def stateOf {ε σ α : Type} : EStateM.Result ε σ α → σ
  | .ok _ state => state
  | .error _ state => state
def Preserves {ε σ α ρ : Type} (project : σ → ρ) (action : EStateM ε σ α) : Prop :=
  ∀ state, project (stateOf (action state)) = project state

end IsaWitness.Std.Kit.Core.ObservationFrame
