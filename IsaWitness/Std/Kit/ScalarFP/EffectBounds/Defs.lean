/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.SimdAccess

@[expose] public section

/-! Compositional write, call and draw-site bounds for scalar FP control programs. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.ScalarFP

structure ProgramEffects (ws : List Loc) (cs : List CallKind) (ks : List Nat) (p : Prog) : Prop where
  writes : p.Writes ws
  calls : p.Calls cs
  choices : p.ChoiceSites ks

namespace ProgramEffects

variable {ws : List Loc} {cs : List CallKind} {ks : List Nat}

end ProgramEffects
end IsaWitness.Std.Forms.ScalarFP
