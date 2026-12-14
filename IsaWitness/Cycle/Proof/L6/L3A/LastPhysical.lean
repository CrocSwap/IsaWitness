/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L3A.AsyncReadOutside
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreLocal

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Leak
namespace IsaWitness.Cycle.Proof.L6.L3A
set_option autoImplicit false


/-- Last physical byte written, even when the list repeats an address. -/
def lastPhysical (ws : List (Nat × BitVec 8)) (p : Nat) : Option (BitVec 8) :=
  (ws.reverse.find? fun w => w.1 == p).map Prod.snd

theorem fold_lastPhysical (ws : List (Nat × BitVec 8)) (p : Nat)
    (m : Std.ExtHashMap Nat (BitVec 8)) :
    (ws.foldl (fun a w => a.insert w.1 w.2) m).get? p =
      (lastPhysical ws p).or (m.get? p) := by
  induction ws generalizing m with
  | nil => simp [lastPhysical]
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    simp only [lastPhysical, List.reverse_cons, List.find?_append,
      Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    cases ws.reverse.find? (fun w => w.1 == p) <;> simp [List.find?_cons]
    by_cases e : w.1 = p <;> simp [e, beq_eq_false_iff_ne.mpr]

theorem lastPhysical_mem {ws : List (Nat × BitVec 8)} {p : Nat} {b : BitVec 8}
    (h : lastPhysical ws p = some b) : (p, b) ∈ ws := by
  unfold lastPhysical at h
  obtain ⟨⟨a, v⟩, e, rfl⟩ := Option.map_eq_some_iff.mp h
  have eq := List.find?_some e
  have ep : a = p := beq_iff_eq.mp eq
  subst a
  exact List.mem_reverse.mp (List.mem_of_find?_eq_some e)

theorem applyUpdate_outside (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : LeafUpdate) (p : Nat) (away : ∀ i < 8, p ≠ u.addr + i) :
    (applyUpdate ee m (some u)).get? p = m.get? p := by
  simp only [applyUpdate]
  generalize h : List.range 8 = l
  have small : ∀ i ∈ l, i < 8 := by simp [← h]
  clear h
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (fun j hj => small j (List.mem_cons_of_mem _ hj))]
    have ne := Ne.symm (away i (small i List.mem_cons_self))
    simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ne]

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
    [pw : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [sl : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreLocal.Facts]

theorem read_update_mem {c : Cfg} {s : State} {x : BitVec 64} {p : Nat} {u : LeafUpdate}
    (ok : okResult (translate c (memOf s) readAccess x) = some (p, some u)) :
    u.addr ∈ (translate c (memOf s) readAccess x).reads := by
  obtain ⟨r, lv, d, t, hw⟩ := sl.okResult_update_leaf _ _ _ _ ok
  by_cases hc : (c.epd || c.vaOutOfRange readAccess x || c.e0pd) = true
  · rw [pw.translate_noleaf _ _ _ _ hc] at ok
    simp [okResult] at ok
  rw [pw.translate_reads _ _ _ _ hc]
  exact (pw.walkFrom_leaf_read c (memOf s) x 4 c.startLevel c.tableBase0 {} lv u.addr d t
    (by rw [hw])).1

end IsaWitness.Cycle.Proof.L6.L3A
