/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.EntryCycle357S

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `EntryNoDataV3Core` — fetch vs exec entry case splitter -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Split a whole-cycle entry between a pre-exec fault (interrupt/fetch-fault/alignment,
preserving `projRegs` with `esrClass t ≠ 21`) and an executed form (`EntryFetchCases` /
`EntryExecCases`). -/
theorem entryFetchOrExec_join {s t : State} {P : Prop}
    (hSplit : (projRegs t = projRegs s ∧ esrClass t ≠ 21) ∨ P)
    (hExec : P → EntryOffset s t ∧ EntryHostPC s t) :
    EntryOffset s t ∧ EntryHostPC s t := by
  rcases hSplit with ⟨heq, hne⟩ | hp
  · exact ⟨entryOffset_of_exact heq, entryHostPC_of_ne_svc hne⟩
  · exact hExec hp

end IsaWitness.Cycle.Proof.User.Syndrome
