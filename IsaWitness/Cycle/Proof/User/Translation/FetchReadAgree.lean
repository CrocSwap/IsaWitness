/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts

@[expose] public noncomputable section

/-! # User Lane L3A (M8): `FetchReadAgree` — EL0 fetch and data read agree on the byte -/

open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Release

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

theorem okResult_some {r : Result} {p : Nat} {u : Option LeafUpdate}
    (h : okResult r = some (p, u)) :
    ∃ (at' : Attrs) (nG gp : Bool),
      r.alts = [{ outcome := .ok p at' nG gp, update := u }] := by
  unfold okResult at h
  rcases hr : r.alts with _ | ⟨⟨o, u'⟩, _ | ⟨y, l⟩⟩
  · simp [hr] at h
  · cases o with
    | ok pa at' nG gp =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨at', nG, gp, rfl⟩
    | fault k l => simp [hr] at h
  · simp [hr] at h

theorem okResult_fetch_read (c : Cfg) (m : PhysMem) (va : BitVec 64)
    {p₁ p₂ : Nat} {u₁ u₂ : Option LeafUpdate}
    (h₁ : okResult (translate c m fetchAccess va) = some (p₁, u₁))
    (h₂ : okResult (translate c m readAccess va) = some (p₂, u₂)) :
    p₁ = p₂ ∧ u₁ = u₂ := by
  obtain ⟨a₁, n₁, g₁, e₁⟩ := okResult_some h₁
  obtain ⟨a₂, n₂, g₂, e₂⟩ := okResult_some h₂
  unfold translate at e₁ e₂
  split at e₁
  · simp at e₁
  split at e₂
  · simp at e₂
  rcases hw : c.walkFrom m va 4 c.startLevel c.tableBase0 {} with
      ⟨reads, _ | ⟨level, a, d, t⟩⟩ <;> simp only [hw] at e₁ e₂
  · simp at e₁
  · simp only [fetchAccess, readAccess] at e₁ e₂
    cases hx : (c.el0Perms t d.toNat).x <;> cases hr : (c.el0Perms t d.toNat).r <;>
      cases hdev : (c.attrs ⟨true, false, false, true⟩ d.toNat).device <;>
      cases hha : c.ha <;> cases hb : d.toNat.testBit 10 <;> simp_all

theorem el0FetchByte_eq_read {s : State} {va : BitVec 64} {b b' : BitVec 8}
    (hf : el0FetchByte? s va = some b) (hr : el0ReadByte? s va = some b') : b = b' := by
  unfold el0FetchByte? at hf
  unfold el0ReadByte? at hr
  rcases hc : cfgAt s va with _ | c
  · simp [hc] at hf
  rcases h1 : okResult (translate c (memOf s) fetchAccess va) with _ | ⟨p₁, u₁⟩
  · simp [hc, h1] at hf
  rcases h2 : okResult (translate c (memOf s) readAccess va) with _ | ⟨p₂, u₂⟩
  · simp only [readAccess] at h2
    simp [hc, h2] at hr
  · obtain ⟨rfl, rfl⟩ := okResult_fetch_read c (memOf s) va h1 h2
    simp only [readAccess] at h2
    simp [hc, h1] at hf
    simp [hc, h2] at hr
    simp_all

end IsaWitness.Cycle.Proof.User.Translation
