/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace IsaWitness.ModelIface.Arch.L3A.Chain
set_option autoImplicit false
set_option maxHeartbeats 1600000


/-- The fields of a single-chain layout. -/
structure ChainLayoutData (c : Cfg) (m : PhysMem) (tb ent : Nat → Nat) (page : Nat) : Prop where
  g4 : c.tgx = .TGx_4KB
  ia48 : c.iaBits = 48
  base0 : c.tableBase0 = tb 0
  tbAligned : ∀ l ≤ 3, tb l % 4096 = 0
  entIn : ∀ l ≤ 3, tb l ≤ ent l ∧ ent l < tb l + 4096 ∧ ent l % 8 = 0
  /-- Every other slot of each table is invalid. -/
  zero : ∀ l ≤ 3, ∀ a, tb l ≤ a → a < tb l + 4096 → a % 8 = 0 → a ≠ ent l →
    (readDesc m c.ee a).toNat.testBit 0 = false
  /-- Levels 0-2: the entry is a table descriptor for the next table. -/
  table : ∀ l < 3, (readDesc m c.ee (ent l)).toNat.testBit 0 = true ∧
    (readDesc m c.ee (ent l)).toNat.testBit 1 = true ∧ c.nextTable (readDesc m c.ee (ent l)).toNat
      = tb (l + 1)
  /-- Level 3: the entry is a non-contiguous page descriptor for `page`. -/
  leaf : c.leafBase 3 (readDesc m c.ee (ent 3)).toNat = page ∧ (readDesc m c.ee (ent
      3)).toNat.testBit 52 = false
  pageAligned : page % 4096 = 0

/-- A single-chain 4 KiB layout over memory `m` for configuration `c` (fields: `chainLayout_iff`).
      -/
def ChainLayout (c : Cfg) (m : PhysMem) (tb ent : Nat → Nat) (page : Nat) : Prop :=
      ChainLayoutData c m tb ent page

/-- In one of the table pages. -/
def InTables (tb : Nat → Nat) (x : Nat) : Prop := ∃ l ≤ 3, tb l ≤ x ∧ x < tb l + 4096 ∧ x % 8 = 0

/-- What a walk from a chain table yields. -/
def Good (tb ent : Nat → Nat) (c : Cfg) (m : PhysMem)
    (p : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)) : Prop :=
  (∀ x ∈ p.1, InTables tb x) ∧
    ∀ lvl a d t, p.2 = .ok (lvl, a, d, t) → lvl = 3 ∧ a = ent 3 ∧ d = readDesc m c.ee (ent 3)

theorem chainLayout_iff {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} :
    ChainLayout c m tb ent page ↔
      c.tgx = .TGx_4KB ∧ c.iaBits = 48 ∧ c.tableBase0 = tb 0 ∧ (∀ l ≤ 3, tb l % 4096 = 0) ∧
      (∀ l ≤ 3, tb l ≤ ent l ∧ ent l < tb l + 4096 ∧ ent l % 8 = 0) ∧
      (∀ l ≤ 3, ∀ a, tb l ≤ a → a < tb l + 4096 → a % 8 = 0 → a ≠ ent l →
        (readDesc m c.ee a).toNat.testBit 0 = false) ∧
      (∀ l < 3, (readDesc m c.ee (ent l)).toNat.testBit 0 = true ∧
        (readDesc m c.ee (ent l)).toNat.testBit 1 = true ∧ c.nextTable (readDesc m c.ee (ent
          l)).toNat = tb (l + 1)) ∧
      (c.leafBase 3 (readDesc m c.ee (ent 3)).toNat = page ∧ (readDesc m c.ee (ent
        3)).toNat.testBit 52 = false) ∧
      page % 4096 = 0 :=
  ⟨fun L => ⟨L.g4, L.ia48, L.base0, L.tbAligned, L.entIn, L.zero, L.table, L.leaf, L.pageAligned⟩,
   fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

theorem startLevel0 {c : Cfg} (g4 : c.tgx = .TGx_4KB) (ia : c.iaBits = 48) : c.startLevel = 0 := by
  simp only [Cfg.startLevel, ia, g4, granuleBits, stride]

/-- An aligned page base OR a small offset is their sum. -/
theorem or_page {b x : Nat} (hb : b % 4096 = 0) (hx : x < 4096) : b ||| x = b + x := by
  have hb' : b = (b >>> 12) <<< 12 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hb', ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hx)]

/-- The descriptor address at level `l ≤ 3` lies in the table page, 8-aligned. -/
theorem descAddr_in {c : Cfg} (g4 : c.tgx = .TGx_4KB) (ia : c.iaBits = 48) {l b : Nat} (hl : l ≤ 3)
    (hb : b % 4096 = 0) (va : BitVec 64) :
    b ≤ c.descAddr l b va ∧ c.descAddr l b va < b + 4096 ∧ c.descAddr l b va % 8 = 0 := by
  have hs := startLevel0 g4 ia
  unfold Cfg.descAddr
  simp only [g4, granuleBits, stride, hs, ia]
  have hf : ∀ msb lsb, msb + 1 - lsb = 9 → field va.toNat msb lsb < 512 := fun msb lsb h => by
    unfold field; rw [h]; exact Nat.mod_lt _ (by decide)
  have hw : field va.toNat (if (l == 0) = true then 47 else (3 - l) * 9 + 12 + 9 - 1) ((3 - l) * 9
      + 12) < 512 := by
    apply hf; split <;> rename_i h <;> simp at h <;> omega
  generalize field va.toNat (if (l == 0) = true then 47 else (3 - l) * 9 + 12 + 9 - 1) ((3 - l) *
      9 + 12) = f at hw ⊢
  rw [Nat.shiftLeft_eq, or_page hb (by omega)]
  omega

theorem step {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} (L : ChainLayoutData c m tb
      ent page)
    (va : BitVec 64) (l : Nat) (hl : l ≤ 3) (fuel : Nat) (t : TablePerms)
    (ih : l < 3 → ∀ t', Good tb ent c m (c.walkFrom m va fuel (l + 1) (tb (l + 1)) t')) :
    Good tb ent c m (c.walkFrom m va (fuel + 1) l (tb l) t) := by
  obtain ⟨hlo, hhi, h8⟩ := descAddr_in L.g4 L.ia48 hl (L.tbAligned l hl) va
  have hin : InTables tb (c.descAddr l (tb l) va) := ⟨l, hl, hlo, hhi, h8⟩
  simp only [Cfg.walkFrom]
  split
  · exact ⟨fun x hx => by simp at hx, fun _ _ _ _ h => by simp at h⟩
  · by_cases ha : c.descAddr l (tb l) va = ent l
    · rcases Nat.lt_or_eq_of_le hl with hl3 | rfl
      · obtain ⟨h0, h1, hn⟩ := L.table l hl3
        rw [ha] at *
        have hne : (l != 3) = true := by simp; omega
        simp only [h0, h1, hne, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_self,
          ite_true, hn]
        obtain ⟨ihr, iho⟩ := ih hl3 _
        refine ⟨fun x hx => ?_, fun lvl a d t' h => iho lvl a d t' h⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨l, hl, (L.entIn l hl).1, (L.entIn l hl).2.1, (L.entIn l hl).2.2⟩
        · exact ihr x hx
      · rw [ha] at *
        clear ih
        refine ⟨fun x hx => ?_, fun lvl a d t' h => ?_⟩
        · simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨3, Nat.le_refl _, (L.entIn 3 hl).1, (L.entIn 3 hl).2.1, (L.entIn 3 hl).2.2⟩
          · revert hx; (repeat' split) <;> simp_all
        · revert h; (repeat' split) <;> simp_all
    · have h0 := L.zero l hl _ hlo hhi h8 ha
      simp only [h0, Bool.not_false, ite_true]
      refine ⟨fun x hx => ?_, fun _ _ _ _ h => by simp at h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact hin

theorem walk_good {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} (L : ChainLayoutData c
      m tb ent page)
    (va : BitVec 64) : Good tb ent c m (c.walkFrom m va 4 c.startLevel c.tableBase0 {}) := by
  rw [startLevel0 L.g4 L.ia48, L.base0]
  refine step L va 0 (by omega) 3 _ fun _ t => ?_
  refine step L va 1 (by omega) 2 _ fun _ t => ?_
  refine step L va 2 (by omega) 1 _ fun _ t => ?_
  exact step L va 3 (Nat.le_refl _) 0 _ fun h => absurd h (by omega)

end IsaWitness.ModelIface.Arch.L3A.Chain
