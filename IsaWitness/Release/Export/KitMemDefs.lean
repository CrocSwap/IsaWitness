/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserReadMapping
public import IsaWitness.Arch.Interface.Translate.View

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

/-- The address with its TBI tag (bits 63:56) cleared (D2473). -/
def untag (x : BitVec 64) : BitVec 64 := x &&& 0x00ffffffffffffff#64

/-- Equal modulo the TBI tag (D2473). -/
def TagEq (x y : BitVec 64) : Prop := untag x = untag y

/-- A low address with a zero tag: `x < 2 ^ 55` (D2473 `Untagged`, a named scope limit: tagged
pointers are outside the summaries). -/
def Untagged (x : BitVec 64) : Prop := x.toNat < 2 ^ 55

/-- The bytes `va + j`, `j < n`, MODULO THE TBI TAG (D2473; see `InFootX` for exact). -/
def InFoot (va : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ j < n, TagEq x (va + BitVec.ofNat 64 j)

/-- **No aliasing and no descriptor self-hit** for a write of `n` bytes at `va` (reviewer-3 A1,
A2, and the write-walk point; A1 modulo the TBI tag, D2473): (A1) a low VA that reads the same PA
(`Translate.el0ReadPA?`) as a
footprint byte is itself in the footprint (no double mapping of the written bytes); (A2) no
footprint PA lies in a translation descriptor that any walk from `s` reads (the store does not
rewrite page tables); (A3) no descriptor read by any walk OF A FOOTPRINT VA (in particular the
store's own write walk, whose AF/DBM updates `ReadDescDisjoint`, stated for read walks, does not
cover) holds a low EL0-readable byte. The deployment discharges all three (single thread, private
anonymous mappings, page tables not EL0-mapped: D-LINUXMAP census). -/
def WriteNoAlias (s : State) (va : BitVec 64) (n : Nat) : Prop :=
  (∀ x : BitVec 64, x.getLsbD 55 = false → ∀ j < n, ∀ pa : Nat,
    el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa → el0ReadPA? s x = some pa → InFoot va n x) ∧
  (∀ j < n, ∀ pa : Nat, el0ReadPA? s (va + BitVec.ofNat 64 j) = some pa →
    ∀ (y : BitVec 64) (c : Cfg) (acc : Access), cfgAt s y = some c →
      ∀ d ∈ (translate c (memOf s) acc y).reads, ¬ (d ≤ pa ∧ pa < d + 8)) ∧
  (∀ (x : BitVec 64) (pa : Nat), x.getLsbD 55 = false → el0ReadPA? s x = some pa →
    ∀ j < n, ∀ (c : Cfg) (acc : Access), cfgAt s (va + BitVec.ofNat 64 j) = some c →
      ∀ d ∈ (translate c (memOf s) acc (va + BitVec.ofNat 64 j)).reads, ∀ i < 8, pa ≠ d + i)

end IsaWitness.Release.Export.KitMem
