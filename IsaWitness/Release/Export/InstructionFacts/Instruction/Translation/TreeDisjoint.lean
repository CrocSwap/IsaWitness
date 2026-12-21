/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk
public import IsaWitness.Release.Instruction.Translation.TreeDisjoint
import IsaWitness.Release.Instruction.Atomic.Synthetic.Layout
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.TreeDisjoint
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Arch.L3A.Tree IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Std.SveV1
set_option autoImplicit false
attribute [local instance] stepSupplier
export _root_.IsaWitness.ModelIface.Arch.L3A.Tree (readDescDisjoint_of_tree)

private def tables := (List.range 4).map (fun l => (l, tbM l))

private theorem mapped (va : BitVec 64) (c : Cfg) (hc : cfgAt st va = some c) :
    TreeLayout c (memOf st) tables [0x20000] := by
  obtain ⟨g, ia, root, align, _, zero, table, leaf, _⟩ := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainWalk.chainLayout_iff.mp (layout va c hc)
  refine ⟨g, ia, ?_, ?_, ?_, ?_, by decide⟩
  · rw [root]
    exact List.mem_map.mpr ⟨0, by decide, rfl⟩
  · intro p hp
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    have bound : l ≤ 3 := Nat.le_of_lt_succ (List.mem_range.mp hl)
    exact ⟨bound, align l bound⟩
  · intro p hp
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
    intro (hl : l < 3) a h1 h2 h3 hv
    have he : a = tbM l := by
      apply Classical.byContradiction
      intro ne
      rw [zero l (by omega) a h1 h2 h3 ne] at hv
      cases hv
    subst a
    exact ⟨(table l hl).2.1, List.mem_map.mpr
      ⟨l + 1, List.mem_range.mpr (by omega), by rw [(table l hl).2.2]⟩⟩
  · intro p hp
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
    intro (hl : l = 3) a h1 h2 h3 hv
    subst l
    have he : a = tbM 3 := by
      apply Classical.byContradiction
      intro ne
      rw [zero 3 (by decide) a h1 h2 h3 ne] at hv
      cases hv
    subst a
    exact ⟨List.mem_singleton.mpr leaf.1, leaf.2⟩

theorem treeInput : IsaWitness.ModelIface.ModelFacts.ForArch ∧
    ∃ (s : State) (tabs : List (Nat × Nat)) (leaves : List Nat),
      (∀ va c, cfgAt s va = some c → TreeLayout c (memOf s) tabs leaves) ∧
      (∀ p ∈ tabs, p.2 % 4096 = 0) ∧ (∀ q ∈ leaves, q % 4096 = 0) ∧
      (∀ p ∈ tabs, ∀ q ∈ leaves, p.2 ≠ q) :=
  ⟨inferInstance, st, tables, [0x20000], mapped, by decide, by decide, by decide⟩

end IsaWitness.Release.Export.InstructionFacts.Instruction.Translation.TreeDisjoint
