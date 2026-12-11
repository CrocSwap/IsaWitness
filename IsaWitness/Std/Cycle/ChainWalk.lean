/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.ChainWalk.Defs
import all IsaWitness.Std.Cycle.ChainWalk.Defs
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

theorem chainLayout_iff {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} :
    ChainLayout c m tb ent page ↔
      c.tgx = .TGx_4KB ∧ c.iaBits = 48 ∧ c.tableBase0 = tb 0 ∧ (∀ l ≤ 3, tb l % 4096 = 0) ∧
      (∀ l ≤ 3, tb l ≤ ent l ∧ ent l < tb l + 4096 ∧ ent l % 8 = 0) ∧
      (∀ l ≤ 3, ∀ a, tb l ≤ a → a < tb l + 4096 → a % 8 = 0 → a ≠ ent l →
        (readDesc m c.ee a).toNat.testBit 0 = false) ∧
      (∀ l < 3, (readDesc m c.ee (ent l)).toNat.testBit 0 = true ∧
        (readDesc m c.ee (ent l)).toNat.testBit 1 = true ∧ c.nextTable (readDesc m c.ee (ent l)).toNat = tb (l + 1)) ∧
      (c.leafBase 3 (readDesc m c.ee (ent 3)).toNat = page ∧ (readDesc m c.ee (ent 3)).toNat.testBit 52 = false) ∧
      page % 4096 = 0 :=
  ⟨fun L => ⟨L.g4, L.ia48, L.base0, L.tbAligned, L.entIn, L.zero, L.table, L.leaf, L.pageAligned⟩,
   fun ⟨a, b, c, d, e, f, g, h, i⟩ => ⟨a, b, c, d, e, f, g, h, i⟩⟩

private theorem startLevel0 {c : Cfg} (g4 : c.tgx = .TGx_4KB) (ia : c.iaBits = 48) : c.startLevel = 0 := by
  simp only [Cfg.startLevel, ia, g4, granuleBits, stride]

/-- An aligned page base OR a small offset is their sum. -/
private theorem or_page {b x : Nat} (hb : b % 4096 = 0) (hx : x < 4096) : b ||| x = b + x := by
  have hb' : b = (b >>> 12) <<< 12 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hb', ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using hx)]

/-- The descriptor address at level `l ≤ 3` lies in the table page, 8-aligned. -/
private theorem descAddr_in {c : Cfg} (g4 : c.tgx = .TGx_4KB) (ia : c.iaBits = 48) {l b : Nat} (hl : l ≤ 3)
    (hb : b % 4096 = 0) (va : BitVec 64) :
    b ≤ c.descAddr l b va ∧ c.descAddr l b va < b + 4096 ∧ c.descAddr l b va % 8 = 0 := by
  have hs := startLevel0 g4 ia
  unfold Cfg.descAddr
  simp only [g4, granuleBits, stride, hs, ia]
  have hf : ∀ msb lsb, msb + 1 - lsb = 9 → field va.toNat msb lsb < 512 := fun msb lsb h => by
    unfold field; rw [h]; exact Nat.mod_lt _ (by decide)
  have hw : field va.toNat (if (l == 0) = true then 47 else (3 - l) * 9 + 12 + 9 - 1) ((3 - l) * 9 + 12) < 512 := by
    apply hf; split <;> rename_i h <;> simp at h <;> omega
  generalize field va.toNat (if (l == 0) = true then 47 else (3 - l) * 9 + 12 + 9 - 1) ((3 - l) * 9 + 12) = f at hw ⊢
  rw [Nat.shiftLeft_eq, or_page hb (by omega)]
  omega

private theorem step {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} (L : ChainLayoutData c m tb ent page)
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
        simp only [h0, h1, hne, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_self, ite_true, hn]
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

private theorem walk_good {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} (L : ChainLayoutData c m tb ent page)
    (va : BitVec 64) : Good tb ent c m (c.walkFrom m va 4 c.startLevel c.tableBase0 {}) := by
  rw [startLevel0 L.g4 L.ia48, L.base0]
  refine step L va 0 (by omega) 3 _ fun _ t => ?_
  refine step L va 1 (by omega) 2 _ fun _ t => ?_
  refine step L va 2 (by omega) 1 _ fun _ t => ?_
  exact step L va 3 (Nat.le_refl _) 0 _ fun h => absurd h (by omega)

/-- **Every descriptor read lies in a table page**, for every VA and access. -/
theorem chain_reads {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} (L : ChainLayout c m tb ent page)
    (acc : Access) (va : BitVec 64) : ∀ x ∈ (translate c m acc va).reads, InTables tb x := by
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · rw [translate_noleaf c m acc va hc]; intro x hx; simp at hx
  · rw [translate_reads c m acc va hc]; exact (walk_good L va).1

/-- **Every successful translation lands in the page**, for every VA and access. -/
theorem chain_ok_page {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} (L : ChainLayout c m tb ent page)
    {acc : Access} {va : BitVec 64} {alt : Alt} {pa : Nat} {a' : Attrs} {nG gp : Bool}
    (hmem : alt ∈ (translate c m acc va).alts) (hout : alt.outcome = .ok pa a' nG gp) :
    page ≤ pa ∧ pa < page + 4096 := by
  have L : ChainLayoutData c m tb ent page := L
  obtain ⟨r, level, a, d, t, _, hw, rfl⟩ := ok_alt_src hmem hout
  have hg := (walk_good L va).2 level a d t (by rw [hw])
  obtain ⟨rfl, rfl, rfl⟩ := hg
  simp only [okAltOf, Outcome.ok.injEq] at hout
  obtain ⟨rfl, -⟩ := hout
  obtain ⟨hpage, h52⟩ := L.leaf
  rw [hpage]
  have ho : c.outputAddr 3 page (readDesc m c.ee (ent 3)).toNat va = ((page >>> 12) <<< 12) ||| (va.toNat % 2 ^ 12) := by
    simp [Cfg.outputAddr, Cfg.contiguous, L.g4, granuleBits, stride, isG64, isG16, isG4, h52]
  rw [ho]
  have hp : (page >>> 12) <<< 12 = page := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; have := L.pageAligned; omega
  rw [hp, or_page L.pageAligned (Nat.mod_lt _ (by decide))]
  have := Nat.mod_lt va.toNat (show 2 ^ 12 > 0 by decide)
  omega

/-- **`DataMemoryBacked` from a single-chain layout.** Every configuration the state selects either disables its walk
(`epd`, or `e0pd` for EL0, e.g. the TTBR1 half with `E0PD1 = 1`) or is the chain; the four table pages and the leaf page are backed RAM,
the leaf page is not a table page, and EL0 data is little-endian. -/
theorem dataMemoryBacked_of_chain (s : State) (tb ent : Nat → Nat) (page : Nat)
    (total : ∀ va : BitVec 64, (cfgAt s va).isSome)
    (chain : ∀ (va : BitVec 64) c, cfgAt s va = some c → (c.epd || c.e0pd) = true ∨ ChainLayout c (memOf s) tb ent page)
    (tbAligned : ∀ l ≤ 3, tb l % 4096 = 0) (pageAligned : page % 4096 = 0)
    (tablesBacked : ∀ l ≤ 3, ∀ i < 4096, BackedRam s (tb l + i))
    (pageBacked : ∀ i < 4096, BackedRam s (page + i)) (page56 : page + 4096 ≤ 2 ^ 56)
    (distinct : ∀ l ≤ 3, tb l ≠ page)
    (little : ∀ k : ArmFull.AccessType, runVal (ArmFull.Functions.BigEndian k) s = some false) :
    DataMemoryBacked s := by
  have reads : ∀ (va : BitVec 64) c, cfgAt s va = some c → ∀ (a : Access) x, x ∈ (translate c (memOf s) a va).reads →
      InTables tb x := by
    intro va c hc a x hx
    rcases chain va c hc with he | L
    · rw [translate_noleaf c _ a va (by revert he; cases c.epd <;> cases c.e0pd <;> simp)] at hx; simp at hx
    · exact chain_reads L a va x hx
  have oks : ∀ (va : BitVec 64) c, cfgAt s va = some c → ∀ (a : Access), ∀ alt ∈ (translate c (memOf s) a va).alts,
      ∀ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp → page ≤ pa ∧ pa < page + 4096 := by
    intro va c hc a alt halt pa attrs nG gp hout
    rcases chain va c hc with he | L
    · rw [translate_noleaf c _ a va (by revert he; cases c.epd <;> cases c.e0pd <;> simp)] at halt
      simp only [List.mem_singleton] at halt; subst halt; cases hout
    · exact chain_ok_page L halt hout
  refine ⟨total, ?_, ?_, ?_, little⟩
  · intro va c hc a _ d hd i hi
    obtain ⟨l, hl, h1, h2, h3⟩ := reads va c hc a d hd
    have := tbAligned l hl
    have := tablesBacked l hl (d + i - tb l) (by omega)
    rwa [show tb l + (d + i - tb l) = d + i by omega] at this
  · intro va c hc a _ alt halt pa attrs nG gp hout
    obtain ⟨h1, h2⟩ := oks va c hc a alt halt pa attrs nG gp hout
    have hpb : pageBase pa = page := by unfold pageBase; omega
    rw [hpb]
    exact ⟨page56, pageBacked⟩
  · intro va c hc a _ _ alt halt pa attrs nG gp hout va' c' hc' a' d hd
    obtain ⟨h1, h2⟩ := oks va c hc a alt halt pa attrs nG gp hout
    obtain ⟨l, hl, h3, h4, h5⟩ := reads va' c' hc' a' d hd
    have := tbAligned l hl
    have hne := distinct l hl
    unfold pageBase
    constructor <;> omega

end IsaWitness.Std.Cycle
