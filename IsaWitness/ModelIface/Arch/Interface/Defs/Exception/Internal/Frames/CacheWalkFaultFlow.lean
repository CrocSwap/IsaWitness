/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.Arch.Interface.Translate.Props
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10
`IsaWitness.Std.Arch.Exception.Internal.Frames.CacheWalkFaultFlow` that ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.UserView.Decode.CacheWalk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
/-- Postcondition for each successful return from a fixed input state. -/
def OkAt {α : Type} (action : SailM α) (s : State) (post : α → State → Prop) : Prop :=
  ∀ v t, action s = .ok v t → post v t

/-- Postconditions for normal and early Sail returns. A model error carries no result postcondition.
  -/
def OkE {ε α : Type} (action : SailME ε α) (s : State)
    (normal : α → State → Prop) (returned : ε → State → Prop) : Prop :=
  OkAt (ExceptT.run action) s (fun r t =>
    match r with
    | .ok v => normal v t
    | .error (.inr v) => returned v t
    | .error (.inl _) => True)

end IsaWitness.Std.UserView.Decode.CacheWalk
