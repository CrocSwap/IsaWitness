/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Syndrome.EntryEsrSyndrome

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `SvcCycleLift` — `EntryOffset` & `EntryHostPC` constructors -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Construct `EntryOffset s t` for an SVC receipt with `PC + 4`. -/
theorem entryOffset_of_svc_pc4 {s t : State}
    (heq : { projRegs t with pc := (projRegs t).pc - 4#64 } = projRegs s)
    (hec : esrClass t = 21) (hsvc : Boundary.cycleSvcWord s ≠ none) :
    EntryOffset s t :=
  ⟨4#64, .inr rfl, heq, fun _ => ⟨hec, hsvc⟩⟩

/-- Construct `EntryOffset s t` for any exact-projection entry (`k = 0#64`). -/
theorem entryOffset_of_exact {s t : State} (heq : projRegs t = projRegs s) :
    EntryOffset s t := by
  refine ⟨0#64, .inl rfl, ?_, fun h => by cases h⟩
  simpa using heq

/-- Construct `EntryHostPC s t` when an SVC receipt advances `PC` by 4. -/
theorem entryHostPC_of_pc_plus4 {s t : State}
    (hpc : (projRegs t).pc = (projRegs s).pc + 4#64) :
    EntryHostPC s t := by
  intro _ _ _
  rw [hpc]
  simp [BitVec.add_sub_cancel]

/-- Construct `EntryHostPC s t` vacuously when `esrClass t ≠ 21`. -/
theorem entryHostPC_of_ne_svc {s t : State} (hne : esrClass t ≠ 21) :
    EntryHostPC s t :=
  fun _ hec _ => (hne hec).elim

/-- Construct `EntryHostPC s t` vacuously when `cycleSvcWord s = none`. -/
theorem entryHostPC_of_no_svc {s t : State} (hno : Boundary.cycleSvcWord s = none) :
    EntryHostPC s t :=
  fun _ _ hsvc => (hsvc hno).elim

end IsaWitness.Cycle.Proof.User.Syndrome
