/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteNoDup
public import IsaWitness.Chip.GB10.SveUniqueByteRows
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- A prefix of the active lanes cannot visit any address twice, including
when the base plus the displacement wraps around. -/
public theorem sve_partial_unique (base : BitVec 64) (offset : Int) (n : Nat)
    (active : Nat → Bool) (bound : n ≤ 256) {done : List Nat}
    (pre : done <+: (List.range' 0 n).filter active) :
    (done.map fun i : Nat => (Sail.BitVec.addInt base ((offset + i) * 1)).toNat).Nodup := by
  obtain ⟨tail,eq⟩ := pre
  have unique := sve_byte_nodup base offset n active bound
  rw [← eq,List.map_append] at unique
  exact (List.pairwise_append.mp unique).1

/-- The failing byte is absent from the completed data events. Each
earlier virtual address and each earlier row occurs at most once. -/
public theorem sve_fault_prefix_unique (base : BitVec 64) (offset : Int) (n : Nat)
    (active : Nat → Bool) (bound : n ≤ 256) {done : List Nat} {i : Nat} {rest : List Nat}
    (cut : (List.range' 0 n).filter active = done ++ i :: rest)
    {rows : List (Option Nat × Nat × Bool)} {wr : Bool}
    (trace : rows = done.map (fun j : Nat =>
      (some (Sail.BitVec.addInt base ((offset + j) * 1)).toNat, 1, wr))) :
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
    (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
    (∀ row, rows.count row ≤ 1) ∧
    some (Sail.BitVec.addInt base ((offset + i) * 1)).toNat ∉ rows.map Prod.fst := by
  let addr := fun j : Nat => (Sail.BitVec.addInt base ((offset + j) * 1)).toNat
  have all := sve_byte_nodup base offset n active bound
  rw [cut,List.map_append,List.map_cons] at all
  obtain ⟨u,p,c,r⟩ := sve_unique_byte_rows (addr := addr) trace
    (sve_partial_unique base offset n active bound ⟨i :: rest,cut.symm⟩)
  refine ⟨u,p,c,r,?_⟩
  rw [trace,List.map_map]
  intro hit
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
  have same : addr j = addr i := Option.some.inj eq
  have bad : addr i ∈ done.map addr := List.mem_map.mpr ⟨j,hj,same⟩
  exact (List.pairwise_append.mp all).2.2 _ bad _ (List.mem_cons_self ..) rfl

end IsaWitness.Chip.GB10
