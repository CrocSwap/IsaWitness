/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.WalkFold
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk

@[expose] public noncomputable section

/-! # User Lane L3A (M8): `WalkDisjoint` — fetch walk reads subset of data walk reads -/

open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Release IsaWitness.Std.Leak

namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

private theorem lowOnes {a b : Nat} (h : a ≤ b) : (2 ^ b - 1) % 2 ^ a = 2 ^ a - 1 := by
  have p := Nat.two_pow_pos a
  have q := Nat.two_pow_pos b
  have l := Nat.mod_lt (2 ^ b - 1) p
  have z : (2 ^ b - 1 + 1) % 2 ^ a = 0 := by
    rw [Nat.sub_add_cancel q]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)
  rw [← Nat.mod_add_mod] at z
  apply Classical.byContradiction
  intro bad
  have less : (2 ^ b - 1) % 2 ^ a + 1 < 2 ^ a := by omega
  rw [Nat.mod_eq_of_lt less] at z
  omega

private theorem in_range_read (c : Cfg) (acc : Access) (x : BitVec 64)
    (ok : c.vaOutOfRange acc x = false) : c.vaOutOfRange readAccess x = false := by
  have le : c.addrTop readAccess ≤ c.addrTop acc := by
    simp only [Cfg.addrTop, readAccess, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> decide
  unfold Cfg.vaOutOfRange at *
  dsimp only at *
  split
  · rfl
  next h =>
    rw [ite_eq_right (by omega : ¬ c.addrTop acc < c.iaBits)] at ok
    have width : c.addrTop readAccess + 1 - c.iaBits ≤ c.addrTop acc + 1 - c.iaBits := by omega
    unfold field at *
    rw [← Nat.mod_mod_of_dvd (x.toNat >>> c.iaBits) (Nat.pow_dvd_pow 2 width)]
    cases u : upperHalf x <;> simp [u] at ok ⊢
    · rw [ok, Nat.zero_mod]
    · rw [ok, lowOnes width]

theorem reads_subset_data [IsaWitness.ModelIface.ModelFacts.ForArch]
    [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    (c : Cfg) (m : PhysMem) (acc : Access) (va : BitVec 64)
    {a : Nat} (ha : a ∈ (translate c m acc va).reads) :
    a ∈ (translate c m readAccess va).reads := by
  have gate (hc : ¬(c.epd || c.vaOutOfRange acc va || c.e0pd) = true) :
      ¬(c.epd || c.vaOutOfRange readAccess va || c.e0pd) = true := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc ⊢
    exact ⟨⟨hc.1.1, in_range_read c acc va hc.1.2⟩, hc.2⟩
  rcases hPW.translate_cases c m acc va with hc | ⟨hc, r, k, l, hw⟩ |
      ⟨hc, r, lv, addr, d, t, hw⟩
  · rw [hPW.translate_noleaf c m acc va hc] at ha
    cases ha
  · rw [hPW.translate_walkErr c m acc va hc hw] at ha
    rw [hPW.translate_walkErr c m readAccess va (gate hc) hw]
    exact ha
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, he⟩ := hPW.translate_ok_shape c m acc va hc hw
    obtain ⟨_, _, _, _, _, _, _, _, _, _, he'⟩ :=
      hPW.translate_ok_shape c m readAccess va (gate hc) hw
    rw [he] at ha
    rw [he']
    exact ha

end IsaWitness.Cycle.Proof.User.Translation
