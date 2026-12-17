/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.TreeWalk
public import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainBacked

/-!
# `L3A.Tree` backing: `DataMemoryBacked` from a tree layout (`ChainBacked`, generalized)

`tree_reads`: a translation reads listed table slots only; `tree_ok_page`: an ok outcome's PA lies
in a listed leaf page; `dataMemoryBacked_of_tree`: listed tables and leaves backed, tables and
leaves disjoint, give `DataMemoryBacked`.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace IsaWitness.ModelIface.Arch.L3A.Tree
open IsaWitness.ModelIface.Arch.L3A.Chain (or_page)
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

theorem tree_reads {c : Cfg} {m : PhysMem} {tabs : List (Nat × Nat)} {leaves : List Nat}
    (L : TreeLayout c m tabs leaves) (acc : Access) (va : BitVec 64) :
    ∀ x ∈ (translate c m acc va).reads, InTabs tabs x := by
  by_cases hc : (c.epd || c.vaOutOfRange acc va || c.e0pd) = true
  · rw [translate_noleaf c m acc va hc]; intro x hx; simp at hx
  · rw [translate_reads c m acc va hc]; exact (walk_good L va).1

theorem tree_ok_page {c : Cfg} {m : PhysMem} {tabs : List (Nat × Nat)} {leaves : List Nat}
    (L : TreeLayout c m tabs leaves)
    {acc : Access} {va : BitVec 64} {alt : Alt} {pa : Nat} {a' : Attrs} {nG gp : Bool}
    (hmem : alt ∈ (translate c m acc va).alts) (hout : alt.outcome = .ok pa a' nG gp) :
    ∃ q ∈ leaves, q ≤ pa ∧ pa < q + 4096 := by
  have L : TreeLayoutData c m tabs leaves := L
  obtain ⟨r, level, a, d, t, _, hw, rfl⟩ := ok_alt_src hmem hout
  obtain ⟨rfl, hls, rfl, h0⟩ := (walk_good L va).2 level a d t (by rw [hw])
  simp only [okAltOf, Outcome.ok.injEq] at hout
  obtain ⟨rfl, -⟩ := hout
  obtain ⟨hq, h52⟩ := leaf_listed L hls h0
  generalize hpg : c.leafBase 3 (readDesc m c.ee a).toNat = page at hq
  have hal := L.leafAligned _ hq
  refine ⟨page, hq, ?_⟩
  have ho : c.outputAddr 3 page (readDesc m c.ee a).toNat va = ((page >>> 12) <<< 12) |||
      (va.toNat % 2 ^ 12) := by
    simp [Cfg.outputAddr, Cfg.contiguous, L.g4, granuleBits, stride, isG64, isG16, isG4, h52]
  rw [ho]
  have hp : (page >>> 12) <<< 12 = page := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [hp, or_page hal (Nat.mod_lt _ (by decide))]
  have := Nat.mod_lt va.toNat (show 2 ^ 12 > 0 by decide)
  omega

theorem dataMemoryBacked_of_tree (s : State) (tabs : List (Nat × Nat)) (leaves : List Nat)
    (total : ∀ va : BitVec 64, (cfgAt s va).isSome)
    (tree : ∀ (va : BitVec 64) c, cfgAt s va = some c → (c.epd || c.e0pd) = true ∨
      TreeLayout c (memOf s) tabs leaves)
    (tabAligned : ∀ p ∈ tabs, p.2 % 4096 = 0) (leafAligned : ∀ q ∈ leaves, q % 4096 = 0)
    (tablesBacked : ∀ p ∈ tabs, ∀ i < 4096, BackedRam s (p.2 + i))
    (leavesBacked : ∀ q ∈ leaves, ∀ i < 4096, BackedRam s (q + i))
    (leaves56 : ∀ q ∈ leaves, q + 4096 ≤ 2 ^ 56)
    (distinct : ∀ p ∈ tabs, ∀ q ∈ leaves, p.2 ≠ q)
    (little : ∀ k : ArmFull.AccessType, runVal (ArmFull.Functions.BigEndian k) s = some false) :
    DataMemoryBacked s := by
  have reads : ∀ (va : BitVec 64) c, cfgAt s va = some c → ∀ (a : Access) x,
      x ∈ (translate c (memOf s) a va).reads → InTabs tabs x := by
    intro va c hc a x hx
    rcases tree va c hc with he | L
    · rw [translate_noleaf c _ a va (by revert he; cases c.epd <;> cases c.e0pd <;> simp)] at hx
      simp at hx
    · exact tree_reads L a va x hx
  have oks : ∀ (va : BitVec 64) c, cfgAt s va = some c → ∀ (a : Access),
      ∀ alt ∈ (translate c (memOf s) a va).alts, ∀ pa attrs nG gp,
        alt.outcome = .ok pa attrs nG gp → ∃ q ∈ leaves, q ≤ pa ∧ pa < q + 4096 := by
    intro va c hc a alt halt pa attrs nG gp hout
    rcases tree va c hc with he | L
    · rw [translate_noleaf c _ a va (by revert he; cases c.epd <;> cases c.e0pd <;> simp)] at halt
      simp only [List.mem_singleton] at halt; subst halt; cases hout
    · exact tree_ok_page L halt hout
  refine ⟨total, ?_, ?_, ?_, little⟩
  · intro va c hc a _ d hd i hi
    obtain ⟨p, hp, h1, h2, h3⟩ := reads va c hc a d hd
    have := tabAligned p hp
    have := tablesBacked p hp (d + i - p.2) (by omega)
    rwa [show p.2 + (d + i - p.2) = d + i by omega] at this
  · intro va c hc a _ alt halt pa attrs nG gp hout
    obtain ⟨q, hq, h1, h2⟩ := oks va c hc a alt halt pa attrs nG gp hout
    have := leafAligned q hq
    have hpb : pageBase pa = q := by unfold pageBase; omega
    rw [hpb]
    exact ⟨leaves56 q hq, leavesBacked q hq⟩
  · intro va c hc a _ _ alt halt pa attrs nG gp hout va' c' hc' a' d hd
    obtain ⟨q, hq, h1, h2⟩ := oks va c hc a alt halt pa attrs nG gp hout
    obtain ⟨p, hp, h3, h4, h5⟩ := reads va' c' hc' a' d hd
    have := tabAligned p hp
    have := leafAligned q hq
    have hne := distinct p hp q hq
    unfold pageBase
    constructor <;> omega

end IsaWitness.ModelIface.Arch.L3A.Tree
