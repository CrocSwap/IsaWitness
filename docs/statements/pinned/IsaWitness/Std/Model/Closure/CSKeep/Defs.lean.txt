/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.Std.Model.Closure.CS

public section

/-!
# `choiceState` is unchanged by every choose-free Sail program

`CsKeep p`: every run of `p` (ok or error) ends in a state with the same `choiceState`. It is `ClosedCS`
(`csClosed`): `chooseAt` only READS `choiceState`, `occLabel` writes `choiceOcc` only, and register / memory /
event writes leave it alone. It is NOT `Closed`: `PreSail.choose` advances `choiceState` (`nextState`), so the
generator `#cs_gen` fails at any function whose call graph reaches the anonymous `choose`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.Kit.Closure.CS
set_option autoImplicit false

open IsaWitness.Std.Kit.Closure (St M)

/-- The final state of a run, on success or error. -/
@[expose]
def fin {ε α : Type} : EStateM.Result ε St α → St
  | .ok _ s => s
  | .error _ s => s

/-- Every run keeps `choiceState`. Irreducible, so a failed rule attempt never evaluates the program. -/
@[irreducible] def CsKeep {α : Type} (p : M α) : Prop := ∀ s : St, (fin (p s)).choiceState = s.choiceState

end IsaWitness.Std.Kit.Closure.CS
