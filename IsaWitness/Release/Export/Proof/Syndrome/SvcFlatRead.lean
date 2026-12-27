/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `SvcFlatRead` — memory/flat-word preservation across SVC -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

namespace IsaWitness.Release.Export.Proof.Syndrome
set_option autoImplicit false

/-- If two states have identical `mem`, their `memOf` functions agree everywhere. -/
theorem memOf_eq_of_mem {s t : State} (hm : t.mem = s.mem) : memOf t = memOf s := by
  unfold memOf; rw [hm]

end IsaWitness.Release.Export.Proof.Syndrome
