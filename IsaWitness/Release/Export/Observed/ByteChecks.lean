/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Bytes
namespace IsaWitness.Release.Observed.Bytes
set_option autoImplicit false
public section
variable {a p : Addr → Prop} {old b : Image}

theorem arbitrary (a p : Addr → Prop) (old b : Image) :
    frame a p old (choose a p old b) ∧
      ∀ q, a q → ¬ p q → choose a p old b q = b q := by
  classical
  constructor
  · intro q h
    rcases h with no|bad
    · simp [choose,no]
    · simp [choose,bad]
  · intro q yes ok
    simp [choose,yes,ok]

theorem preserve (a p : Addr → Prop) (old : Image) : frame a p old old :=
  fun _ _ => rfl

theorem exactIf (h : ∀ q, b q ≠ old q → a q ∧ ¬ p q) : frame a p old b := by
  intro q barred
  apply Classical.byContradiction
  intro ne
  exact barred.elim (fun no => no (h q ne).1) (h q ne).2

theorem activeOptions (ids : List Nat) (addr : Int → Addr) (i : Nat) (_mem : i ∈ ids)
    (pa : Addr → Addr) (bad : Addr → Prop) (fault : bad (pa (addr i))) (old b : Image) :
    ∃ y, sve ids addr pa bad old y ∧ y (pa (addr i)) = old (pa (addr i)) ∧
      ∀ j ∈ ids, ¬ bad (pa (addr j)) → y (pa (addr j)) = b (pa (addr j)) := by
  have H := arbitrary (fun q => ∃ j ∈ ids, pa (addr j) = q) bad old b
  exact ⟨_,H.1,H.1 _ (.inr fault),fun j hj ok => H.2 _ ⟨j,hj,rfl⟩ ok⟩

theorem storeOptions (ws : List (Bool × Addr)) (multi : Prop) (pa : Addr → Addr)
    (bad : Addr → Prop) (old b : Image) :
    ∃ y, ordinary ws multi pa bad old y ∧
      ∀ va, multi → (true,va) ∈ ws → ¬ bad (pa va) → y (pa va) = b (pa va) := by
  have H := arbitrary (fun q => multi ∧ ∃ va, (true,va) ∈ ws ∧ pa va = q) bad old b
  exact ⟨_,H.1,fun va hm hw ok => H.2 _ ⟨hm,va,hw,rfl⟩ ok⟩

end
end IsaWitness.Release.Observed.Bytes
