/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Translate.Defs.Draws` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Translate.Proof
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
/-- A computation that always succeeds and leaves the state unchanged (an oracle draw at a fixed
  label). -/
def Quiet {α : Type} (m : SailM α) : Prop := ∀ t : State, ∃ v, m t = .ok v t

/-- Rewrite form: the value is whatever the oracle gives; the state is unchanged. -/
noncomputable def Quiet.val {α : Type} {m : SailM α} (h : Quiet m) (t : State) : α :=
    Classical.choose (h t)

end IsaWitness.Std.Translate.Proof
