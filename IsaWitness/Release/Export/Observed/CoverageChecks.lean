/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Coverage
public import IsaWitness.Release.Export.Observed.PayloadChecks
open IsaWitness.Std
namespace IsaWitness.Release.Observed.Bytes
set_option autoImplicit false
public section
variable {m : Mapping} {ids : List Nat} {addr : Int → Addr} {i : Nat}
    {s t : State} {seen : Addr → Option (BitVec 8)} {ws : List (Bool × Addr)} {q : Addr}

theorem sameByte (h : present m s t seen q) (eq : decode seen q = memory s q) :
    ∃ x, s.mem.get? q.toNat = some x ∧ seen q = some x := by
  obtain ⟨pre,_,post⟩ := h.2 q h.1
  have same (a b : Option (BitVec 8)) (p : a.isSome) (v : b.isSome)
      (e : b.getD 0 = a.getD 0) : ∃ x, a = some x ∧ b = some x := by
    cases a with
    | none => cases p
    | some x =>
      cases b with
      | none => cases v
      | some y => exact ⟨x,rfl,congrArg some (show y = x from e)⟩
  exact same _ _ pre post eq

theorem observedFault (h : observedStore m ids addr i s t seen (m.pa (addr i))) :
    ∃ x, s.mem.get? (m.pa (addr i)).toNat = some x ∧ seen (m.pa (addr i)) = some x :=
  sameByte h.1 ((storeFrame h.2).1 h.1.1)

theorem observedInactive (h : observedStore m ids addr i s t seen q)
    (notActive : ∀ j ∈ ids, m.pa (addr j) ≠ q) :
    ∃ x, s.mem.get? q.toNat = some x ∧ seen q = some x := by
  apply sameByte h.1
  apply Classical.byContradiction
  intro diff
  obtain ⟨j,mem,eq⟩ := ((storeFrame h.2).2 q h.1.1 diff).1
  exact notActive j mem eq

theorem observedSingle (h : observedCut m ws i s t seen q) (single : ¬m.multi) :
    ∃ x, s.mem.get? q.toNat = some x ∧ seen q = some x :=
  sameByte h.1 (Classical.byContradiction fun ne => single (ordinaryFrame h.2 q h.1.1 ne).1)

theorem observedOrdinaryFault (h : observedCut m ws i s t seen q)
    {wr : Bool} {va : Addr} (hit : ws[i]? = some (wr,va)) (eq : m.pa va = q) :
    ∃ x, s.mem.get? q.toNat = some x ∧ seen q = some x :=
  sameByte h.1 (Classical.byContradiction fun ne =>
    (ordinaryFrame h.2 q h.1.1 ne).2.2.2 wr va hit eq)

theorem noEmpty (none : ∀ a, ¬m.domain a) : ¬present m s t seen q := fun h => none _ h.1

end
end IsaWitness.Release.Observed.Bytes
