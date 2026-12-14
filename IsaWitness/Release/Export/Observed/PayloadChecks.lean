/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Payload
public import IsaWitness.Release.Export.Observed.ByteChecks
open IsaWitness.Std
namespace IsaWitness.Release.Observed.Bytes
set_option autoImplicit false
public section
variable {m : Mapping} {ids : List Nat} {addr : Int → Addr} {i : Nat}
    {s t : State} {b : Image} {ws : List (Bool × Addr)}

theorem storeFrame (h : storeRun m ids addr i s t b) :
    (m.domain (m.pa (addr i)) → b (m.pa (addr i)) = memory s (m.pa (addr i))) ∧
    ∀ q, m.domain q → b q ≠ memory s q →
      (∃ j ∈ ids, m.pa (addr j) = q) ∧ q ≠ m.pa (addr i) ∧ ¬ m.blocked q := by
  refine ⟨fun d => h.2 _ d (.inr (.inl rfl)), fun q d diff => ?_⟩
  exact ⟨Classical.byContradiction fun no => diff (h.2 _ d (.inl no)),
    fun eq => diff (h.2 _ d (.inr (.inl eq))),fun bad => diff (h.2 _ d (.inr (.inr (.inl bad))))⟩

theorem ordinaryFrame (h : cutRun m ws i s t b) :
    ∀ q, m.domain q → b q ≠ memory s q →
      m.multi ∧ (∃ va, (true,va) ∈ ws ∧ m.pa va = q) ∧ ¬ m.blocked q ∧
        ∀ wr va, ws[i]? = some (wr,va) → m.pa va ≠ q := by
  intro q dom diff
  have active := Classical.byContradiction fun no => diff (h.2.2 q dom (.inl no))
  exact ⟨active.1,active.2,fun no => diff (h.2.2 q dom (.inr (.inl no))),
    fun wr va cut eq => diff (h.2.2 q dom (.inr (.inr ⟨wr,va,cut,eq⟩)))⟩

theorem attachStore (h : storeAt m ids addr i t b)
    (pre : dataFrame m (fun q => ∃ j ∈ ids, m.pa (addr j) = q) (m.deny (addr i)) s (memory t)) :
    storeRun m ids addr i s t b :=
  ⟨h,fun q d protectedAt => (h.2 q protectedAt).trans (pre q d protectedAt)⟩

theorem attachCut (lt : i < ws.length) (h : cutAt m ws i t b)
    (pre : dataFrame m (fun q => m.multi ∧ ∃ va, (true,va) ∈ ws ∧ m.pa va = q)
      (fun q => m.blocked q ∨ ∃ wr va, ws[i]? = some (wr,va) ∧ m.pa va = q) s (memory t)) :
    cutRun m ws i s t b := by
  refine ⟨lt,h,fun q d p => Eq.trans (h q ?_) (pre q d p)⟩
  exact p.imp_right (fun x => x.imp_right Or.inr)

/-- A non-prefix regression. The fault is at 1. Location 2 may have
    a third value. The same substitution at 1 or inactive 3 is rejected. -/
theorem nonPrefix (s : State) (v : BitVec 8) :
    let m : Mapping := ⟨id,fun _ => True,fun _ => False,True⟩
    let addr := fun j : Int => BitVec.ofNat 64 j.toNat
    let change := fun z q : Addr => if q = z then v else memory s q
    storeRun m [0,1,2] addr 1 s s (change 2) ∧
    (v ≠ memory s 1 → ¬storeRun m [0,1,2] addr 1 s s (change 1)) ∧
    (v ≠ memory s 3 → ¬storeRun m [0,1,2] addr 1 s s (change 3)) := by
  intro m addr change
  have f : sve [0,1,2] addr m.pa (m.deny (addr 1)) (memory s) (change 2) := by
    apply exactIf
    intro q ne
    by_cases eq : q = 2
    · subst q
      exact ⟨⟨2,by decide,rfl⟩,by simp [Mapping.deny,m,addr]⟩
    exact (ne (by simp only [change,eq,↓reduceIte])).elim
  refine ⟨⟨⟨by decide,f⟩,fun q _ h => f q h⟩,fun ne h => ne ((storeFrame h).1 trivial),?_⟩
  intro ne h
  obtain ⟨j,mem,eq⟩ := ((storeFrame h).2 3 trivial ne).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> simp [m,addr] at eq

end
end IsaWitness.Release.Observed.Bytes
