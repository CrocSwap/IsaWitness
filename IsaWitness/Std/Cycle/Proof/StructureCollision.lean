/- SPDX-License-Identifier: Apache-2.0 -/
module
public import Init

/-! # D393 StructureCollision: a pigeonhole bound for syndrome pairs with a fixed class

A map from 128-bit values to pairs of 64-bit words whose first component always carries exception class `0x24`
(bits 26..31) has at most `2 ^ 122` values, so it identifies two distinct inputs (`ec24_pair_collision`). Proved
from a core pigeonhole lemma for `Fin` (`fin_pigeonhole`), without Mathlib. -/

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- **Pigeonhole for `Fin`.** -/
theorem fin_pigeonhole (n m : Nat) (h : Fin n → Fin m) (hlt : m < n) : ∃ i j, i ≠ j ∧ h i = h j := by
  apply Classical.byContradiction
  intro hne
  have inj : ∀ i j, h i = h j → i = j := fun i j e =>
    Classical.byContradiction fun ne => hne ⟨i, j, ne, e⟩
  have nd : ((List.finRange n).map h).Nodup :=
    List.Pairwise.map h (fun a b hab e => hab (inj a b e)) (List.nodup_finRange n)
  have sub : (List.finRange n).map h ⊆ List.finRange m := fun x _ => List.mem_finRange x
  have le := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_finRange] at le
  omega

/-- Pigeonhole for bitvectors. -/
theorem bitVec_pigeonhole {n m : Nat} (h : BitVec n → BitVec m) (hlt : m < n) :
    ∃ i j, i ≠ j ∧ h i = h j := by
  have hp : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide) hlt
  obtain ⟨i, j, ne, e⟩ := fin_pigeonhole (2 ^ n) (2 ^ m) (fun i => (h (BitVec.ofFin i)).toFin) hp
  refine ⟨BitVec.ofFin i, BitVec.ofFin j, fun eq => ne ?_, ?_⟩
  · exact congrArg BitVec.toFin eq
  · exact BitVec.toFin_inj.mp e

private theorem bit_of_slice {x y : BitVec 64} {s n : Nat} (hs : x.extractLsb' s n = y.extractLsb' s n)
    {k : Nat} (h1 : s ≤ k) (h2 : k < s + n) : x.getLsbD k = y.getLsbD k := by
  have := congrArg (fun z => z.getLsbD (k - s)) hs
  have hk : k - s < n := by omega
  have hk' : s + (k - s) = k := by omega
  simpa [BitVec.getLsbD_extractLsb', hk, hk'] using this

private theorem class_slice {x : BitVec 64} (h : (x.toNat >>> 26) % 64 = 0x24) : x.extractLsb' 26 6 = 0x24#6 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat]
  simpa using h

/-- The code dropping the fixed class field: 26 + 32 + 64 = 122 bits. -/
private theorem code_inj {p q : BitVec 64 × BitVec 64} (hp : (p.1.toNat >>> 26) % 64 = 0x24)
    (hq : (q.1.toNat >>> 26) % 64 = 0x24)
    (e : (p.1.extractLsb' 32 32 ++ p.1.extractLsb' 0 26) ++ p.2 =
      (q.1.extractLsb' 32 32 ++ q.1.extractLsb' 0 26) ++ q.2) : p = q := by
  have bit : ∀ k, k < 122 → ((p.1.extractLsb' 32 32 ++ p.1.extractLsb' 0 26) ++ p.2).getLsbD k =
      ((q.1.extractLsb' 32 32 ++ q.1.extractLsb' 0 26) ++ q.2).getLsbD k := fun k _ => by rw [e]
  have ec : p.1.extractLsb' 26 6 = q.1.extractLsb' 26 6 := (class_slice hp).trans (class_slice hq).symm
  have h2 : p.2 = q.2 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := bit k (by omega)
    simp only [BitVec.getLsbD_append] at this
    simpa [hk] using this
  have h1 : p.1 = q.1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases a : k < 26
    · have := bit (64 + k) (by omega)
      have b1 : ¬ (64 + k < 64) := by omega
      have b2 : 64 + k - 64 < 26 := by omega
      have b3 : 64 + k - 64 = k := by omega
      simp only [BitVec.getLsbD_append] at this
      simpa [BitVec.getLsbD_extractLsb', b1, b2, b3, a] using this
    · by_cases b : k < 32
      · exact bit_of_slice ec (by omega) (by omega)
      · have := bit (64 + 26 + (k - 32)) (by omega)
        have b1 : ¬ (64 + 26 + (k - 32) < 64) := by omega
        have b2 : ¬ (64 + 26 + (k - 32) - 64 < 26) := by omega
        have b3 : 64 + 26 + (k - 32) - 64 - 26 = k - 32 := by omega
        have b4 : k - 32 < 32 := by omega
        have b5 : 32 + (k - 32) = k := by omega
        simp only [BitVec.getLsbD_append] at this
        simpa [BitVec.getLsbD_extractLsb', b1, b2, b3, b4, b5] using this
  exact Prod.ext h1 h2

/-- **StructureCollision.** -/
theorem ec24_pair_collision (f : BitVec 128 → BitVec 64 × BitVec 64)
    (hf : ∀ i, ((f i).1.toNat >>> 26) % 64 = 0x24) : ∃ i j, i ≠ j ∧ f i = f j := by
  obtain ⟨i, j, ne, e⟩ := bitVec_pigeonhole
    (fun i => ((f i).1.extractLsb' 32 32 ++ (f i).1.extractLsb' 0 26) ++ (f i).2) (show 32 + 26 + 64 < 128 by decide)
  exact ⟨i, j, ne, code_inj (hf i) (hf j) e⟩

end
end IsaWitness.Std.Cycle.Proof
