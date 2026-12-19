/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.EntryCycle387

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `UndefinedProjectionCore` — undefined handler projection lift -/

open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Composing a pre-raise `projRegs` equality with an undefined-handler `projRegs` equality
yields both `EntryOffset` and `EntryOffsetFP` (`UndefinedProjection`). -/
theorem undefined_entryOffset_of_proj {s u t : State}
    (hpre : projRegs u = projRegs s) (hpost : projRegs t = projRegs u) :
    projRegs t = projRegs s ∧ EntryOffset s t ∧ EntryOffsetFP s t := by
  have heq : projRegs t = projRegs s := hpost.trans hpre
  exact ⟨heq, entryOffset_of_exact heq, entryOffsetFP_of_entryOffset (entryOffset_of_exact heq)⟩

end IsaWitness.Cycle.Proof.User.Syndrome
