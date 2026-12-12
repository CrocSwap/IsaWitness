/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.OutcomeDefs

/-! # Lane A row A29 (decision 285, statement): an exception outcome of a cycle from EL0 ends above EL0 -/

@[expose] public section

namespace IsaWitness.Std.Cycle

open Sail ArmFull IsaWitness.Std

set_option autoImplicit false

/-- Every exception outcome (`CycleExc`) of a cycle that starts at EL0 ends at EL1, EL2 or EL3. -/
def CycleExcAboveEL0 : Prop :=
  ∀ (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) (cls : ExceptionClass),
    CycleExc real inv s t cls → s.regs.PSTATE.EL = 0#2 → t.regs.PSTATE.EL ≠ 0#2

end IsaWitness.Std.Cycle
