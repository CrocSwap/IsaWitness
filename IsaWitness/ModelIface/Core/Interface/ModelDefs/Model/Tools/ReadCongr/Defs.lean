/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import ArmFull
public import Lean
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.Choice.Defs.DeadDraw
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Model.Tools.ReadCongr.Defs` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Kit.Tools.ReadCongr
open Lean Meta Elab Command
set_option autoImplicit false
/-- A successful value of `r₁` is a successful value of `r₂` (the final states may differ). -/
@[expose]
def OkCongr {ε σ α : Type} (r₁ r₂ : EStateM.Result ε σ α) : Prop :=
  ∀ v t, r₁ = .ok v t → ∃ t', r₂ = .ok v t'

/-- The successful value of a result (`okVal (m s)` is `Translate.Equiv.runVal m s` by definition).
  -/
@[expose]
def okVal {ε σ α : Type} : EStateM.Result ε σ α → Option α
  | .ok a _ => some a
  | .error _ _ => none

end IsaWitness.Std.Kit.Tools.ReadCongr
