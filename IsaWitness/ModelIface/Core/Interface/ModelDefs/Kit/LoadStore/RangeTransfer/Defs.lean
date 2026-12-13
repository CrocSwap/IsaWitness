/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs`
that ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.RangeTransfer
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
def programFrom {α : Type} (start : Nat) : Nat → (Nat → α → (α → Prog) → Prog) → α → (α → Prog) →
    Prog
  | 0, _, accum, next => next accum
  | n + 1, step, accum, next =>
      step start accum fun value => programFrom (start + 1) n step value next

def program {α : Type} (count : Nat) (step : Nat → α → (α → Prog) → Prog)
    (accum : α) (next : α → Prog) : Prog := programFrom 0 count step accum next

noncomputable def model {α : Type} (count : Nat) (step : Int → α → SailM α) (accum : α) : SailM α :=
  forIn (RangeFold.bounds count) accum (fun i a => .yield <$> step i a)

end IsaWitness.Std.RangeTransfer
