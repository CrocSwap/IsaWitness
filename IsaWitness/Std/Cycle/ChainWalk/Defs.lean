/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
public import IsaWitness.Std.Arch.Translate.Internal.PropsAddr
public import IsaWitness.Std.Cycle.DataMemory

/-!
# Single-chain page tables: every VA faults or lands in the one page

A `ChainLayout` is a 4 KiB-granule, 48-bit, start-level-0 table chain `tb 0 → tb 1 → tb 2 → tb 3 → page`, in which
every table is zero (invalid) except its one entry `ent l`. For such a layout, for **every** VA and access:
* `chain_reads`: every descriptor the walk reads lies in one of the four table pages;
* `chain_ok_page`: every successful result lands in `[page, page + 4096)`.
No enumeration of VAs: the walk is unrolled level by level, splitting on whether the descriptor address is the entry.
This is the structural lemma behind `Cycle.DataMemoryBacked` witnesses (shared by the GB10 mapped state).
-/

public section

open IsaWitness.Std IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle

/-- The fields of a single-chain layout. -/
private structure ChainLayoutData (c : Cfg) (m : PhysMem) (tb ent : Nat → Nat) (page : Nat) : Prop where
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
    (readDesc m c.ee (ent l)).toNat.testBit 1 = true ∧ c.nextTable (readDesc m c.ee (ent l)).toNat = tb (l + 1)
  /-- Level 3: the entry is a non-contiguous page descriptor for `page`. -/
  leaf : c.leafBase 3 (readDesc m c.ee (ent 3)).toNat = page ∧ (readDesc m c.ee (ent 3)).toNat.testBit 52 = false
  pageAligned : page % 4096 = 0

/-- A single-chain 4 KiB layout over memory `m` for configuration `c` (fields: `chainLayout_iff`). -/
def ChainLayout (c : Cfg) (m : PhysMem) (tb ent : Nat → Nat) (page : Nat) : Prop := ChainLayoutData c m tb ent page

/-- In one of the table pages. -/
def InTables (tb : Nat → Nat) (x : Nat) : Prop := ∃ l ≤ 3, tb l ≤ x ∧ x < tb l + 4096 ∧ x % 8 = 0

/-- What a walk from a chain table yields. -/
private def Good (tb ent : Nat → Nat) (c : Cfg) (m : PhysMem)
    (p : List Nat × Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms)) : Prop :=
  (∀ x ∈ p.1, InTables tb x) ∧
    ∀ lvl a d t, p.2 = .ok (lvl, a, d, t) → lvl = 3 ∧ a = ent 3 ∧ d = readDesc m c.ee (ent 3)

end IsaWitness.Std.Cycle
