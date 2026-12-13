/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section

/-! # Location algebra: laws of `Loc.copy`

Core [F] ModelDefs (D617): v10 `IsaWitness/Std/Model/UserView/LocAlg/Defs.lean` verbatim (defs
only); the signed
`Exception.EntryFps` opens this namespace. -/

open IsaWitness.ModelIface.Model
namespace IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std
set_option autoImplicit false

/-- Two locations overlap when they are equal or are `z i` and its low half `vlow i`. -/
def overlap : Loc → Loc → Bool
  | .z i, .vlow j => i == j
  | .vlow i, .z j => i == j
  | l, l' => l == l'

/-! ## Agreement at one location -/

/-- `a` and `b` have the same content at `l`. -/
def AgreeAt (l : Loc) (a b : Regs) : Prop := l.copy a b = b

/-- Allowed overlaps between an agreement list `V` and a write list `W`: equal locations, or `vlow i
∈ V` with
`z i ∈ W`. -/
def OverlapOK (V W : List Loc) : Prop :=
  ∀ l ∈ V, ∀ l' ∈ W, overlap l l' = true → l = l' ∨ ∃ i, l = .vlow i ∧ l' = .z i

end IsaWitness.Std.UserView.LocAlg
