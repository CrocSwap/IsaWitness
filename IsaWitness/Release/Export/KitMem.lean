/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebLdpRead

/-!
# `Release.Export.KitMem`: the card's memory view with own writes (D1999; kit L3.7)

Beyond the flag-only memory view (`PlannedReadPost`, `SvebCycleTaken.cycle_taken`): a store's
post (`PlannedWritePost`, the write twin of `PlannedReadPost`, produced by the store kit) and the
card's invariant `OwnWritesView` (CardFrame rev 2's `CardOwnWrites = W ∪ StackScratch`, Doug
21:05Z): from the card's entry, every low EL0-readable byte outside the own-write set is
unchanged. Loads, ALU and branches keep it (`ownWrites_flag`); stores whose footprint is inside the
set keep it (`ownWrites_store`), under no aliasing and no descriptor self-hit (`WriteNoAlias`,
reviewer-3 A1-A3); a later load reads the stored bytes (`store_readback`).
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.KitMem
open IsaWitness.Std IsaWitness.Std.Mem.Store IsaWitness.Std.Translate
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

/-- The bytes `va + j`, `j < n` (wrapping `BitVec` addresses: reviewer-3 S2). -/
def InFoot (va : BitVec 64) (n : Nat) (x : BitVec 64) : Prop := ∃ j < n, x = va + BitVec.ofNat 64 j

/-- **No aliasing and no descriptor self-hit** for a write of `n` bytes at `va` (reviewer-3 A1,
A2, and the write-walk point): (A1) a low VA that reads the same PA (`Translate.el0ReadPA?`) as a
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

/-- **Write twin of `PlannedReadPost`** (btypenext's store lemmas produce it): registers unchanged
except as the caller's form says (here: unchanged by the call), and under `ReadDescDisjoint`
every low EL0-readable byte OUTSIDE the footprint is unchanged and every footprint byte reads
the stored data (little-endian). -/
def PlannedWritePost (s : State) (va : BitVec 64) (n : Nat) (data : BitVec (n * 8)) (t : State) :
    Prop :=
  t.regs = s.regs ∧
  (IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s → WriteNoAlias s va n →
    (∀ x : BitVec 64, x.getLsbD 55 = false → ¬ InFoot va n x →
      el0ReadByte? t x = el0ReadByte? s x) ∧
    ∀ j < n, el0ReadByte? t (va + BitVec.ofNat 64 j) = some (data.extractLsb' (8 * j) 8))

/-- **The card's memory view with own writes** (CardFrame rev 2, `CardOwnWrites = W ∪
StackScratch`, Doug 21:05Z): from the card's entry state `s0` to `s`, every low EL0-readable byte
outside the own-write set `Own` is unchanged. Flag-only cycles keep it; stores inside `Own` keep
it. -/
def OwnWritesView (s0 s : State) (Own : BitVec 64 → Prop) : Prop :=
  ∀ x : BitVec 64, x.getLsbD 55 = false → ¬ Own x → el0ReadByte? s x = el0ReadByte? s0 x

theorem ownWrites_refl (s0 : State) (Own : BitVec 64 → Prop) : OwnWritesView s0 s0 Own :=
  fun _ _ _ => rfl

/-- A step that keeps every low EL0-readable byte (a load's `PlannedReadPost`, ALU, branch) keeps
the view. -/
theorem ownWrites_flag {s0 s t : State} {Own : BitVec 64 → Prop} (h : OwnWritesView s0 s Own)
    (hk : ∀ x : BitVec 64, x.getLsbD 55 = false → el0ReadByte? t x = el0ReadByte? s x) :
    OwnWritesView s0 t Own :=
  fun x hx ho => (hk x hx).trans (h x hx ho)

/-- A planned write whose footprint is inside `Own` keeps the view. -/
theorem ownWrites_store {s0 s t : State} {Own : BitVec 64 → Prop} {va : BitVec 64} {n : Nat}
    {data : BitVec (n * 8)} (h : OwnWritesView s0 s Own) (hW : PlannedWritePost s va n data t)
    (hdis : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s) (hna : WriteNoAlias s va n)
    (hsub : ∀ x, InFoot va n x → Own x) : OwnWritesView s0 t Own :=
  fun x hx ho => ((hW.2 hdis hna).1 x hx (fun hf => ho (hsub x hf))).trans (h x hx ho)

/-- A load after stores reads the stored byte: the value lemma's input for reading back the
card's own writes. -/
theorem store_readback {s t : State} {va : BitVec 64} {n : Nat} {data : BitVec (n * 8)}
    (hW : PlannedWritePost s va n data t) (hdis : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint s)
    (hna : WriteNoAlias s va n) {j : Nat} (hj : j < n) :
    el0ReadByte? t (va + BitVec.ofNat 64 j) = some (data.extractLsb' (8 * j) 8) :=
  (hW.2 hdis hna).2 j hj

end IsaWitness.Release.Export.KitMem
end
