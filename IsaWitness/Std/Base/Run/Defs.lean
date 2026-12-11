/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema

@[expose] public section

/-!
# Running effect programs: equation lemmas

State-passing equations for `Prog.run`, one per constructor, tagged `@[simp]`, so that a run can be
evaluated by rewriting without unfolding the monad.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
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

/-- Discharges `Prog.Writes ws p` and `Prog.Calls cs p` for a concrete program: constructors, then decidable
membership of footprints and call classes. -/
macro "prog_effects" : tactic =>
  `(tactic| repeat' (first
    | (intro _)
    | decide
    | (simp only [Call.kind, Mem.Call.kind, Exc.kind, List.mem_cons, List.mem_singleton, or_true, true_or, reduceCtorEq]; done)
    | constructor))

/-- (v2.4) `prog_effects [defs]`: as `prog_effects`, for large footprints. It tries `decide` before introducing a
binder (so a whole membership `∀ l ∈ fp, l ∈ ws` is decided at once), and otherwise unfolds the named footprint
definitions and closes membership goals with `simp_all` and `decide := true`. -/
syntax "prog_effects" "[" ident,* "]" : tactic

macro_rules
  | `(tactic| prog_effects [$ds,*]) => `(tactic| repeat' (first
      | decide
      | (simp only [Call.kind, Mem.Call.kind, Exc.kind, List.mem_cons, List.mem_singleton, or_true, true_or,
          reduceCtorEq]; done)
      | (unfold $[$ds:ident]* at *; simp_all (config := { decide := true }); done)
      | (simp_all (config := { decide := true }); done)
      | (intro _)
      | constructor))

end
end IsaWitness.Std

