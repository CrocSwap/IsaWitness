/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Interface.SveV1.B

public section
namespace IsaWitness.Std.SveV1
set_option autoImplicit false

variable {pass fault : Nat → State → State → Prop} {s t : State}
  {xs done : List Nat} {pending : Option Nat}

theorem ByteFold.cut (run : ByteFold pass fault xs s t done pending) :
    match pending with
    | none => done = xs
    | some i => ∃ rest, xs = done ++ i :: rest := by
  induction run with
  | done => rfl
  | stop => exact ⟨_, rfl⟩
  | @next _ _ _ i _ _ last _ _ ih =>
    cases last with
    | none => exact congrArg (List.cons i) ih
    | some j =>
      obtain ⟨rest, e⟩ := ih
      exact ⟨rest, congrArg (List.cons i) e⟩

theorem foldFacts : FoldFacts where
  complete h := h.cut
  strictCut h := h.cut

theorem byteOrder (n : Nat) (active : Nat → Bool) :
    ((List.range' 0 n).filter active).Pairwise (· < ·) :=
  (List.pairwise_lt_range' 1).filter active

theorem byteNoDup (base : BitVec 64) (n : Nat) (active : Nat → Bool) (bound : n ≤ 256) :
    (((List.range' 0 n).filter active).map fun i =>
      (base + BitVec.ofNat 64 i).toNat).Nodup := by
  apply List.pairwise_map.mpr
  refine (byteOrder n active).imp_of_mem ?_
  intro i j _ hj lt
  obtain ⟨k,hk,e⟩ := List.mem_range'.mp (List.mem_filter.mp hj).1
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem byteRowsNoDup (base : BitVec 64) (n : Nat) (active : Nat → Bool)
    (bound : n ≤ 256) (wr : Bool) :
    (((List.range' 0 n).filter active).map fun i =>
      (some (base + BitVec.ofNat 64 i).toNat, 1, wr)).Nodup := by
  apply List.pairwise_map.mpr
  have unique := List.pairwise_map.mp (byteNoDup base n active bound)
  exact unique.imp fun neq eq => neq (Option.some.inj (congrArg Prod.fst eq))

theorem BytePlan.order (p : BytePlan) : p.lanes.Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem BytePlan.noDup (p : BytePlan) :
    (p.lanes.map fun i => (p.va i).toNat).Nodup := by
  apply List.pairwise_map.mpr
  refine p.order.imp_of_mem ?_
  intro i j _ hj lt
  have h := (List.mem_filter.mp hj).2
  have bound : p.stride * j < 256 := by
    apply Nat.lt_of_not_ge
    intro hn
    rw [BitVec.getLsbD_of_ge _ _ hn] at h
    contradiction
  have pos : 0 < p.stride := by unfold BytePlan.stride; exact Nat.pow_pos (by decide)
  have := Nat.le_mul_of_pos_left j pos
  simp only [BytePlan.va, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end IsaWitness.Std.SveV1
