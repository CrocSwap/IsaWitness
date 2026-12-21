/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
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


end IsaWitness.ModelIface.Arch.L3A.Chain
