/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L1: `ReadableLeaf.fetch_read` (D1040, v10 `Release.Premises.ReadableLeaf`) -/

open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User
set_option autoImplicit false

private theorem okResult_some {r : Result} {p : Nat} {u : Option LeafUpdate}
    (h : okResult r = some (p, u)) :
    ∃ a ng gp, r.alts = [{ outcome := .ok p a ng gp, update := u }] := by
  unfold okResult at h
  rcases hA : r.alts with _ | ⟨x, xs⟩
  · simp [hA] at h
  · cases xs with
    | cons _ _ => simp [hA] at h
    | nil =>
      rcases x with ⟨o, u'⟩
      cases o with
      | fault _ _ => simp [hA] at h
      | ok p' a ng gp =>
        simp only [hA, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨a, ng, gp, rfl⟩

theorem readableLeaf_fetch_read {s : State} {va : BitVec 64} (h : ReadableLeaf s va)
    {b : BitVec 8} (hf : el0FetchByte? s va = some b) : el0ReadByte? s va = some b := by
  unfold el0FetchByte? at hf
  unfold el0ReadByte?
  rcases hc : cfgAt s va with _ | c
  · simp [hc] at hf
  rcases h1 : okResult (translate c (memOf s) fetchAccess va) with _ | ⟨p, u⟩
  · simp [hc, h1] at hf
  obtain ⟨hr, hp⟩ := h c hc
  have h2 : okResult (translate c (memOf s) readAccess va) = some (p, u) := by
    obtain ⟨at', ng, gp, e⟩ := okResult_some h1
    unfold translate at e ⊢
    split at e
    · simp at e
    next hgate =>
      have hg : (c.epd || c.vaOutOfRange readAccess va || c.e0pd) = false := by
        simp only [Bool.or_eq_true, not_or] at hgate
        simp [hr, hgate]
      rw [ite_eq_right (by simp [hg])]
      rcases hw : c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {} with
        ⟨reads, _ | ⟨level, a, d, t⟩⟩
      · simp [hw] at e
      · have hh := hp _ _ _ _ _ hw
        simp only [hw, fetchAccess] at e
        cases hx : (c.el0Perms t d.toNat).x <;>
          cases hd : (c.attrs fetchAccess d.toNat).device <;>
          cases ha : c.ha <;> cases hb : d.toNat.testBit 10 <;>
          simp [fetchAccess] at hd <;>
          simp [hx, hd, ha, hb] at e <;>
          simp_all [okResult, readAccess, fetchAccess]
  simp only [readAccess] at h2
  simp [hc, h1] at hf
  simpa [h2] using hf

end IsaWitness.Cycle.Proof.User
