/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainWalk

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace IsaWitness.ModelIface.Arch.L3A.Chain
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

theorem chain_reads {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} (L : ChainLayout c m
      tb ent page)
    (acc : Access) (va : BitVec 64) : ∀ x ∈ (translate c m acc va).reads, InTables tb x := by
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · rw [translate_noleaf c m acc va hc]; intro x hx; simp at hx
  · rw [translate_reads c m acc va hc]; exact (walk_good L va).1


theorem chain_ok_page {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat} (L : ChainLayout c
      m tb ent page)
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
  have ho : c.outputAddr 3 page (readDesc m c.ee (ent 3)).toNat va = ((page >>> 12) <<< 12) |||
      (va.toNat % 2 ^ 12) := by
    simp [Cfg.outputAddr, Cfg.contiguous, L.g4, granuleBits, stride, isG64, isG16, isG4, h52]
  rw [ho]
  have hp : (page >>> 12) <<< 12 = page := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; have := L.pageAligned; omega
  rw [hp, or_page L.pageAligned (Nat.mod_lt _ (by decide))]
  have := Nat.mod_lt va.toNat (show 2 ^ 12 > 0 by decide)
  omega


theorem dataMemoryBacked_of_chain (s : State) (tb ent : Nat → Nat) (page : Nat)
    (total : ∀ va : BitVec 64, (cfgAt s va).isSome)
    (chain : ∀ (va : BitVec 64) c, cfgAt s va = some c → (c.epd || c.e0pd) = true ∨ ChainLayout c
      (memOf s) tb ent page)
    (tbAligned : ∀ l ≤ 3, tb l % 4096 = 0) (pageAligned : page % 4096 = 0)
    (tablesBacked : ∀ l ≤ 3, ∀ i < 4096, BackedRam s (tb l + i))
    (pageBacked : ∀ i < 4096, BackedRam s (page + i)) (page56 : page + 4096 ≤ 2 ^ 56)
    (distinct : ∀ l ≤ 3, tb l ≠ page)
    (little : ∀ k : ArmFull.AccessType, runVal (ArmFull.Functions.BigEndian k) s = some false) :
    DataMemoryBacked s := by
  have reads : ∀ (va : BitVec 64) c, cfgAt s va = some c → ∀ (a : Access) x, x ∈ (translate c
      (memOf s) a va).reads →
      InTables tb x := by
    intro va c hc a x hx
    rcases chain va c hc with he | L
    · rw [translate_noleaf c _ a va (by revert he; cases c.epd <;> cases c.e0pd <;> simp)] at hx;
      simp at hx
    · exact chain_reads L a va x hx
  have oks : ∀ (va : BitVec 64) c, cfgAt s va = some c → ∀ (a : Access), ∀ alt ∈ (translate c
      (memOf s) a va).alts,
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

end IsaWitness.ModelIface.Arch.L3A.Chain
