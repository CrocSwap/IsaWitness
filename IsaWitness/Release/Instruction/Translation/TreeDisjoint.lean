/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.TreeBacked
public import IsaWitness.ModelIface.Arch.Export.UserTree
public import IsaWitness.Cycle.Export.UserReadState

/-!
# `Release.Instruction.Translation.TreeDisjoint`: `ReadDescDisjoint` from a tree layout

Walk reads lie in listed table pages, EL0-readable PAs in listed leaf pages; with the two lists'
pages distinct, no EL0-readable byte is a descriptor byte (`readDescDisjoint_of_tree`). Over the
tree layouts of `ModelIface.Arch.Export.UserTree` and `Cycle.Export.UserReadState`'s reads.
-/

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.TreeBacked
namespace IsaWitness.ModelIface.Arch.L3A.Tree
set_option autoImplicit false

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

theorem readDescDisjoint_of_tree (s : State) (tabs : List (Nat × Nat)) (leaves : List Nat)
    (tree : ∀ (va : BitVec 64) c, cfgAt s va = some c → TreeLayout c (memOf s) tabs leaves)
    (tabAligned : ∀ p ∈ tabs, p.2 % 4096 = 0) (leafAligned : ∀ q ∈ leaves, q % 4096 = 0)
    (distinct : ∀ p ∈ tabs, ∀ q ∈ leaves, p.2 ≠ q) :
    IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s := by
  intro x y c pa hc hp a ha i hi
  obtain ⟨p, hpt, h1, h2, h3⟩ := tree_reads (tree y c hc) _ _ a ha
  unfold el0ReadPA? at hp
  cases hx : cfgAt s x with
  | none => rw [hx] at hp; cases hp
  | some d =>
    rw [hx] at hp
    change (okResult (translate d (memOf s) ⟨false, true, false, true⟩ x)).bind
      (fun p => some p.1) = some pa at hp
    unfold okResult at hp
    split at hp
    · rename_i p' attrs ng gp upd he
      cases hp
      have hm : (⟨.ok p' attrs ng gp, upd⟩ : Alt) ∈
          (translate d (memOf s) ⟨false, true, false, true⟩ x).alts :=
        by rw [he]; exact List.mem_singleton_self _
      obtain ⟨q, hq, h4, h5⟩ := tree_ok_page (tree x d hx) hm rfl
      have := tabAligned p hpt
      have := leafAligned q hq
      have := distinct p hpt q hq
      omega
    · cases hp

end IsaWitness.ModelIface.Arch.L3A.Tree
