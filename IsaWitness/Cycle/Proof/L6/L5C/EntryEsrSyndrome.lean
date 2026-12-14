/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Premises

@[expose] public noncomputable section

/-! # L6 Lane L5C (`M3` A40): `EntryEsrSyndrome` — `EntryOffset` & `EntryHostPC` EC corollaries -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.L6.L5C
set_option autoImplicit false

/-- Exception Class (EC, bits [31:26]) of `Boundary.entryEsr t`. -/
def esrClass (t : State) : Nat := ((Boundary.entryEsr t).toNat >>> 26) % 64

/-- Under `EntryOffset s t`, any non-SVC exception class (`esrClass t ≠ 0x15`) preserves
`projRegs` identically (`OtherCycleSyndrome` / `EntryOffset` exactness). -/
theorem entryOffset_exact_of_ne_svc {s t : State} (h : EntryOffset s t)
    (hne : esrClass t ≠ 21) : projRegs t = projRegs s := by
  obtain ⟨k, hk, heq, h4⟩ := h
  rcases hk with rfl | rfl
  · simpa using heq
  · exact (hne (h4 rfl).1).elim

/-- Under `EntryOffset s t`, when `cycleSvcWord s = none`, `projRegs t = projRegs s`. -/
theorem entryOffset_exact_of_no_svc {s t : State} (h : EntryOffset s t)
    (hno : Boundary.cycleSvcWord s = none) : projRegs t = projRegs s := by
  obtain ⟨k, hk, heq, h4⟩ := h
  rcases hk with rfl | rfl
  · simpa using heq
  · exact ((h4 rfl).2 hno).elim

/-- Data abort (`EC = 0x24 = 36`) under `EntryOffset` preserves `projRegs`. -/
theorem entryOffset_ec24_exact {s t : State} (h : EntryOffset s t) (ec : esrClass t = 36) :
    projRegs t = projRegs s :=
  entryOffset_exact_of_ne_svc h (by omega)

/-- BTI exception (`EC = 0x0D = 13`) under `EntryOffset` preserves `projRegs`. -/
theorem entryOffset_ec0d_exact {s t : State} (h : EntryOffset s t) (ec : esrClass t = 13) :
    projRegs t = projRegs s :=
  entryOffset_exact_of_ne_svc h (by omega)

/-- Unknown/undefined exception (`EC = 0x00 = 0`) under `EntryOffset` preserves `projRegs`. -/
theorem entryOffset_ec00_exact {s t : State} (h : EntryOffset s t) (ec : esrClass t = 0) :
    projRegs t = projRegs s :=
  entryOffset_exact_of_ne_svc h (by omega)

/-- System access trap (`EC = 0x18 = 24`) under `EntryOffset` preserves `projRegs`. -/
theorem entryOffset_ec18_exact {s t : State} (h : EntryOffset s t) (ec : esrClass t = 24) :
    projRegs t = projRegs s :=
  entryOffset_exact_of_ne_svc h (by omega)

/-- Under `EntryHostPC s t`, a host SVC receipt (`EC = 0x15`, `cycleSvcWord s ≠ none`)
advances the saved PC by exactly 4 bytes. -/
theorem entryHostPC_svc_pc {s t : State} (h : EntryHostPC s t) (host : SvcHost s)
    (ec : esrClass t = 21) (svc : Boundary.cycleSvcWord s ≠ none) :
    (projRegs t).pc = (projRegs s).pc + 4#64 := by
  have hsub := h host ec svc
  rw [← hsub]
  simp [BitVec.sub_add_cancel]

end IsaWitness.Cycle.Proof.L6.L5C
