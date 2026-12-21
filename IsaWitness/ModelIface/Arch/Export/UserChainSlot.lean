/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.L3A.ChainWalkDefs
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainBacked
/-!
# `UserChainSlot`: a successful chain walk pins the VA's table indices

`UserChainLow`'s `slots`/`index_zero`/`chain_low`, generalized from slot 0 (`ent = tb`) to any slots
`ent`. If an allowed translation of `va` succeeds under a `ChainLayout c m tb ent page`, then at
each level `i ≤ 3` the VA's 9-bit index times 8 is `ent i - tb i` (`chain_slot`). So `va`'s bits
47:12 are the chain's one page, and every other VA in the configuration's range faults.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
namespace IsaWitness.ModelIface.Arch.L3A.Chain
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

omit hMF in
private theorem slotsE {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat}
    (L : ChainLayoutData c m tb ent page) (va : BitVec 64) (fuel l : Nat) (hl : l ≤ 3)
    (t : TablePerms) (ok : ∃ e, (c.walkFrom m va fuel l (tb l) t).2 = .ok e) :
    ∀ i, l ≤ i → i ≤ 3 → c.descAddr i (tb i) va = ent i := by
  induction fuel generalizing l t with
  | zero => simp [Cfg.walkFrom] at ok
  | succ fuel ih =>
    obtain ⟨e, he⟩ := ok
    obtain ⟨hlo, hhi, h8⟩ := descAddr_in L.g4 L.ia48 hl (L.tbAligned l hl) va
    simp only [Cfg.walkFrom] at he
    split at he
    · contradiction
    by_cases ha : c.descAddr l (tb l) va = ent l
    · intro i hlo' hhi'
      by_cases hi : i = l
      · exact hi.symm ▸ ha
      have lt : l < 3 := by omega
      obtain ⟨h0, h1, hn⟩ := L.table l lt
      have hne : (l != 3) = true := by simp; omega
      simp only [ha, h0, h1, hne, Bool.not_true, Bool.false_eq_true, ite_false, Bool.and_self,
        ite_true, hn] at he
      exact ih (l+1) lt _ ⟨e, he⟩ i (by omega) hhi'
    · have h0 := L.zero l hl _ hlo hhi h8 ha
      simp [h0] at he

omit hMF in
private theorem index_slot {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat}
    (L : ChainLayoutData c m tb ent page) (va : BitVec 64) (i : Nat) (hi : i ≤ 3)
    (h : c.descAddr i (tb i) va = ent i) :
    tb i + va.toNat / 2 ^ ((3 - i)*9+12) % 512 * 8 = ent i := by
  simp only [Cfg.descAddr, L.g4, granuleBits, stride, startLevel0 L.g4 L.ia48, L.ia48,
    field, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at h
  have he : (if (i == 0) = true then 47 else (3 - i)*9+12+9-1) + 1 - ((3 - i)*9+12) = 9 := by
    split <;> rename_i h0 <;> simp at h0 <;> omega
  rw [he, or_page (L.tbAligned i hi) (by omega)] at h
  simpa using h

/-- **A successful walk pins the indices.** At each level `i ≤ 3`, `va`'s index is the slot's. -/
theorem chain_slot {c : Cfg} {m : PhysMem} {tb ent : Nat → Nat} {page : Nat}
    (L : ChainLayout c m tb ent page) {va : BitVec 64} {acc : Access} {a : Alt}
    {pa : Nat} {attrs : Attrs} {ng gp : Bool}
    (ha : a ∈ (translate c m acc va).alts) (ok : a.outcome = .ok pa attrs ng gp) :
    ∀ i ≤ 3, tb i + va.toNat / 2 ^ ((3 - i)*9+12) % 512 * 8 = ent i := by
  have L : ChainLayoutData c m tb ent page := L
  obtain ⟨r, l, addr, d, t, _, hw, rfl⟩ := ok_alt_src ha ok
  rw [startLevel0 L.g4 L.ia48, L.base0] at hw
  have all := slotsE L va 4 0 (by decide) {} ⟨_, congrArg Prod.snd hw⟩
  exact fun i hi => index_slot L va i hi (all i (Nat.zero_le _) hi)

end IsaWitness.ModelIface.Arch.L3A.Chain
