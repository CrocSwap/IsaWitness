/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Base.Interface.FormSchema

@[expose] public noncomputable section

/-!
# Running effect programs: equation lemmas

State-passing equations for `Prog.run`, one per constructor, tagged `@[simp]`, so that a run can be
evaluated by rewriting without unfolding the monad.
-/
open IsaWitness.ModelIface.Model
namespace IsaWitness.Std
open IsaWitness.ModelIface
set_option autoImplicit false
set_option autoImplicit false
noncomputable section

/-- The state after the next occurrence label of draw site `site` is taken. -/
def bumpState (site : Nat) (s : State) : State :=
  { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }

/-- The label the next draw at `site` uses. -/
def nextLabel (site : Nat) (s : State) : ChoiceLabel := .occ site (s.choiceOcc.getD site 0)

/-- The state after the draw sites `ks` are advanced, in order. -/
def skipState (ks : List Nat) (s : State) : State := ks.foldl (fun s k => bumpState k s) s

namespace Prog

end Prog

end
end IsaWitness.Std

