/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.RangeFold
public import IsaWitness.Std.Model.Run

@[expose] public section

/-! Effectful finite Sail ranges with one ordered program continuation for each iteration. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.RangeTransfer

def programFrom {α : Type} (start : Nat) : Nat → (Nat → α → (α → Prog) → Prog) → α → (α → Prog) → Prog
  | 0, _, accum, next => next accum
  | n + 1, step, accum, next => step start accum fun value => programFrom (start + 1) n step value next

def program {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog)
    (accum : α) (next : α → Prog) : Prog := programFrom 0 count step accum next

noncomputable def model {α : Type} (count : Nat) (step : Int → α → SailM α) (accum : α) : SailM α :=
  forIn (RangeFold.bounds count) accum (fun i a => .yield <$> step i a)

end IsaWitness.Std.RangeTransfer
