/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainWalk

/-!
# `L3A.Tree`: multi-leaf 4 KiB table layouts (D2293 / pipeline W2b)

`ChainWalk`'s `ChainLayout` has one valid slot per table and one leaf page. A recorded state maps
several pages (code, objects, stack), so its tables form a tree. `TreeLayout c m tabs leaves`:
the listed table pages `tabs` (level, base) contain the root; every valid slot of a level 0-2
table is a table descriptor for a listed next-level table, and every valid slot of a level-3 table
is a non-contiguous page descriptor for a listed leaf page. `walk_good`: every walk reads only
listed table slots and its leaf (if any) is a valid level-3 slot of a listed table.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace IsaWitness.ModelIface.Arch.L3A.Tree
open IsaWitness.ModelIface.Arch.L3A.Chain (startLevel0 descAddr_in)
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- The fields of a tree layout. -/
structure TreeLayoutData (c : Cfg) (m : PhysMem) (tabs : List (Nat × Nat)) (leaves : List Nat) :
    Prop where
  g4 : c.tgx = .TGx_4KB
  ia48 : c.iaBits = 48
  root : (0, c.tableBase0) ∈ tabs
  tabOk : ∀ p ∈ tabs, p.1 ≤ 3 ∧ p.2 % 4096 = 0
  /-- Levels 0-2: every valid slot is a table descriptor for a listed next-level table. -/
  table : ∀ p ∈ tabs, p.1 < 3 → ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
    (readDesc m c.ee a).toNat.testBit 0 = true →
    (readDesc m c.ee a).toNat.testBit 1 = true ∧
      (p.1 + 1, c.nextTable (readDesc m c.ee a).toNat) ∈ tabs
  /-- Level 3: every valid slot is a non-contiguous page descriptor for a listed leaf. -/
  leaf : ∀ p ∈ tabs, p.1 = 3 → ∀ a, p.2 ≤ a → a < p.2 + 4096 → a % 8 = 0 →
    (readDesc m c.ee a).toNat.testBit 0 = true →
    c.leafBase 3 (readDesc m c.ee a).toNat ∈ leaves ∧ (readDesc m c.ee a).toNat.testBit 52 = false
  leafAligned : ∀ q ∈ leaves, q % 4096 = 0

/-- A multi-leaf 4 KiB layout over memory `m` for configuration `c`. -/
def TreeLayout (c : Cfg) (m : PhysMem) (tabs : List (Nat × Nat)) (leaves : List Nat) : Prop :=
  TreeLayoutData c m tabs leaves

/-- An 8-aligned slot of a listed table page. -/
def InTabs (tabs : List (Nat × Nat)) (x : Nat) : Prop :=
  ∃ p ∈ tabs, p.2 ≤ x ∧ x < p.2 + 4096 ∧ x % 8 = 0

/-- An 8-aligned slot of a listed level-3 table page. -/
def LeafSlot (tabs : List (Nat × Nat)) (x : Nat) : Prop :=
  ∃ p ∈ tabs, p.1 = 3 ∧ p.2 ≤ x ∧ x < p.2 + 4096 ∧ x % 8 = 0

/-- What a walk from a listed table yields. -/
def Good (tabs : List (Nat × Nat)) (c : Cfg) (m : PhysMem)
    (p : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)) : Prop :=
  (∀ x ∈ p.1, InTabs tabs x) ∧
    ∀ lvl a d t, p.2 = .ok (lvl, a, d, t) →
      lvl = 3 ∧ LeafSlot tabs a ∧ d = readDesc m c.ee a ∧ d.toNat.testBit 0 = true

theorem step {c : Cfg} {m : PhysMem} {tabs : List (Nat × Nat)} {leaves : List Nat}
    (L : TreeLayoutData c m tabs leaves) (va : BitVec 64) (l b : Nat) (hp : (l, b) ∈ tabs)
    (fuel : Nat) (t : TablePerms)
    (ih : l < 3 → ∀ b' t', (l + 1, b') ∈ tabs →
      Good tabs c m (c.walkFrom m va fuel (l + 1) b' t')) :
    Good tabs c m (c.walkFrom m va (fuel + 1) l b t) := by
  obtain ⟨hl, hb⟩ := L.tabOk _ hp
  obtain ⟨hlo, hhi, h8⟩ := descAddr_in L.g4 L.ia48 hl hb va
  have hin : InTabs tabs (c.descAddr l b va) := ⟨_, hp, hlo, hhi, h8⟩
  simp only [Cfg.walkFrom]
  split
  · exact ⟨fun x hx => by simp at hx, fun _ _ _ _ h => by simp at h⟩
  · by_cases h0 : (readDesc m c.ee (c.descAddr l b va)).toNat.testBit 0 = true
    · rcases Nat.lt_or_eq_of_le hl with hl3 | rfl
      · obtain ⟨h1, hn⟩ := L.table _ hp hl3 _ hlo hhi h8 h0
        have hne : (l != 3) = true := by simp; omega
        simp only [h0, h1, hne, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_self,
          ite_true]
        obtain ⟨ihr, iho⟩ := ih hl3 _ _ hn
        refine ⟨fun x hx => ?_, fun lvl a d t' h => iho lvl a d t' h⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hin
        · exact ihr x hx
      · clear ih
        have hls : LeafSlot tabs (c.descAddr 3 b va) := ⟨_, hp, rfl, hlo, hhi, h8⟩
        refine ⟨fun x hx => ?_, fun lvl a d t' h => ?_⟩
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hin
          · revert hx; (repeat' split) <;> simp_all
        · revert h; (repeat' split) <;> simp_all <;> (rintro rfl rfl rfl rfl; exact ⟨hls, h0⟩)
    · simp only [Bool.not_eq_true] at h0
      simp only [h0, Bool.not_false, ite_true]
      refine ⟨fun x hx => ?_, fun _ _ _ _ h => by simp at h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact hin

/-- **Every walk of a tree layout** reads listed table slots only; a leaf is a valid level-3 slot
of a listed table. -/
theorem walk_good {c : Cfg} {m : PhysMem} {tabs : List (Nat × Nat)} {leaves : List Nat}
    (L : TreeLayoutData c m tabs leaves) (va : BitVec 64) :
    Good tabs c m (c.walkFrom m va 4 c.startLevel c.tableBase0 {}) := by
  rw [startLevel0 L.g4 L.ia48]
  have h3 : ∀ b t, (3, b) ∈ tabs → Good tabs c m (c.walkFrom m va 1 3 b t) :=
    fun b t hp => step L va 3 b hp 0 t fun h => absurd h (by omega)
  have h2 : ∀ b t, (2, b) ∈ tabs → Good tabs c m (c.walkFrom m va 2 2 b t) :=
    fun b t hp => step L va 2 b hp 1 t fun _ b' t' hp' => h3 b' t' hp'
  have h1 : ∀ b t, (1, b) ∈ tabs → Good tabs c m (c.walkFrom m va 3 1 b t) :=
    fun b t hp => step L va 1 b hp 2 t fun _ b' t' hp' => h2 b' t' hp'
  exact step L va 0 _ L.root 3 {} fun _ b' t' hp' => h1 b' t' hp'

/-- The leaf of a tree walk is a listed page, non-contiguous. -/
theorem leaf_listed {c : Cfg} {m : PhysMem} {tabs : List (Nat × Nat)} {leaves : List Nat}
    (L : TreeLayoutData c m tabs leaves) {a : Nat} (ha : LeafSlot tabs a)
    (h0 : (readDesc m c.ee a).toNat.testBit 0 = true) :
    c.leafBase 3 (readDesc m c.ee a).toNat ∈ leaves ∧
      (readDesc m c.ee a).toNat.testBit 52 = false := by
  obtain ⟨p, hp, h3, hlo, hhi, h8⟩ := ha
  exact L.leaf p hp h3 a hlo hhi h8 h0

end IsaWitness.ModelIface.Arch.L3A.Tree
