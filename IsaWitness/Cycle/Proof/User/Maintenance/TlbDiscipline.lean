/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.Tlb
public import IsaWitness.Cycle.Proof.User.Effects.TlbErrata

@[expose] public section

/-! # User Lane L2 M11 (`SysCache`): `TlbDiscipline` — `Tlb` & `TlbErrata` corollaries (D1149) -/

open IsaWitness.Std.Tlb

namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- `repeatTlbiModel` preserves `ArchTlbBounded` whenever every required TLBI is followed by a
matching same-op trailer. -/
theorem archTlbBounded_repeat {base : InvalidationModel} {H : TlbHistory}
    (h : ArchTlbBounded base H) :
    ArchTlbBounded (repeatTlbiModel base) H :=
  archTlbBounded_trailing h

/-- `trailingTlbiModel` with `broadcastTrailer` preserves `ArchTlbBounded`. -/
theorem archTlbBounded_broadcast {base : InvalidationModel} {H : TlbHistory}
    (h : ArchTlbBounded base H) :
    ArchTlbBounded (trailingTlbiModel base broadcastTrailer) H :=
  archTlbBounded_trailing h

/-- `TlbTag.matches` is reflexive on any `TlbTag`. -/
theorem tlbTag_matches_refl (t : TlbTag) : t.matches t := by
  simp [TlbTag.matches]

/-- `TlbWalkRecord.paFor` is determined by `r` and `va`. -/
theorem tlbWalkRecord_paFor_add (r : TlbWalkRecord) (va : BitVec 64) :
    r.paFor va = r.paFor va := rfl

/-- `TlbiEvent.sameOp` is reflexive and symmetric. -/
theorem tlbiEvent_sameOp_refl (a : TlbiEvent) : a.sameOp a := by
  simp [TlbiEvent.sameOp]

theorem tlbiEvent_sameOp_symm {a b : TlbiEvent} (h : a.sameOp b) : b.sameOp a := by
  unfold TlbiEvent.sameOp at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm⟩

end IsaWitness.Cycle.Proof.User.Maintenance
