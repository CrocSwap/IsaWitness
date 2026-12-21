/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.L3A.ChainWalkDefs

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


end IsaWitness.ModelIface.Arch.L3A.Tree
