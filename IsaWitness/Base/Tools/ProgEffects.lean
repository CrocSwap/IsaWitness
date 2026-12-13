/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
/-
D651 (Doug: tooling kind [T]): the `prog_effects` tactic, moved verbatim out of
Base.Interface.Run (a tactic is tooling, not vocabulary). Generic tooling: it imports only Base [F].
-/
module
public import IsaWitness.Base.Interface.FormSchema

@[expose] public section

namespace IsaWitness.Std
open IsaWitness.ModelIface

/-- Discharges `Prog.Writes ws p` and `Prog.Calls cs p` for a concrete program: constructors, then
decidable membership of footprints and call classes. -/
macro "prog_effects" : tactic =>
  `(tactic| repeat' (first
    | (intro _)
    | decide
    | (simp only [Call.kind, Mem.Call.kind, Exc.kind, List.mem_cons, List.mem_singleton, or_true,
        true_or, reduceCtorEq]; done)
    | constructor))

/-- (v2.4) `prog_effects [defs]`: as `prog_effects`, for large footprints. It tries `decide` before
introducing a binder (so a whole membership `∀ l ∈ fp, l ∈ ws` is decided at once), and otherwise
unfolds the named footprint definitions and closes membership goals with `simp_all` and
`decide := true`. -/
syntax "prog_effects" "[" ident,* "]" : tactic

macro_rules
  | `(tactic| prog_effects [$ds,*]) => `(tactic| repeat' (first
      | decide
      | (simp only [Call.kind, Mem.Call.kind, Exc.kind, List.mem_cons, List.mem_singleton, or_true,
          true_or,
          reduceCtorEq]; done)
      | (unfold $[$ds:ident]* at *; simp_all (config := { decide := true }); done)
      | (simp_all (config := { decide := true }); done)
      | (intro _)
      | constructor))

end IsaWitness.Std
