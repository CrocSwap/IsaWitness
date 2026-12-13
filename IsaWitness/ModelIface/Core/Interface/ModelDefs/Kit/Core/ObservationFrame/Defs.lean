/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import Sail
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.Core.ObservationFrame.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Kit.Core.ObservationFrame
def stateOf {ε σ α : Type} : EStateM.Result ε σ α → σ
  | .ok _ state => state
  | .error _ state => state

def Preserves {ε σ α ρ : Type} (project : σ → ρ) (action : EStateM ε σ α) : Prop :=
  ∀ state, project (stateOf (action state)) = project state

end IsaWitness.Std.Kit.Core.ObservationFrame
