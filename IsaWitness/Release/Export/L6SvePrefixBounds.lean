/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.M
public import IsaWitness.Forms.Export.SveV1.B

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Chip IsaWitness.Chip.GB10
set_option autoImplicit false

variable {rows : List (Option Nat × Nat × Bool)} {wr : Bool}

theorem dataSizeEq (bytes : ∀ row ∈ rows, row.2.1 = 1) :
    (rows.map fun row => row.2.1).sum = rows.length := by
  induction rows with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, bytes a (by simp), ih (fun r h => bytes r (by simp [h])),
      List.length_cons, Nat.add_comm]

theorem dataSize (bound : rows.length ≤ 16)
    (access : ∀ row ∈ rows, ∃ va, row = (some va, 1, wr)) :
    (rows.map fun row => row.2.1).sum ≤ 16 := by
  rw [dataSizeEq]
  · exact bound
  intro row h
  obtain ⟨_, rfl⟩ := access row h
  rfl

theorem gb10Lanes {r : Regs} (matched : MatchesChipFull gb10 r)
    {width : Nat} (valid : width ∈ [8, 16, 32, 64]) :
    Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt r).toNat width) ≤ 16 := by
  rw [matchedLength matched]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl | rfl | rfl | rfl <;> decide

variable {n i : Nat} {active : Nat → Bool} {done rest : List Nat}

theorem strictPrefix (cut : (List.range' 0 n).filter active = done ++ i :: rest) :
    done.length < n := by
  have h := List.length_filter_le active (List.range' 0 n)
  rw [cut, List.length_append, List.length_cons, List.length_range'] at h
  omega

theorem faultBound (bound : n ≤ 16) (cut : (List.range' 0 n).filter active = done ++ i :: rest)
    {addr : Nat → Nat} (trace : rows = done.map (fun j : Nat => (some (addr j), 1, wr))) :
    rows.length ≤ 15 ∧ (rows.map fun row => row.2.1).sum ≤ 15 := by
  have size : (rows.map fun row => row.2.1).sum = rows.length := by
    apply dataSizeEq
    rw [trace]
    intro row h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl
  rw [size, trace, List.length_map]
  have := strictPrefix cut
  omega

private theorem offsets (base : BitVec 64) (offset : Int) (bound : n ≤ 256) :
    (((List.range' 0 n).filter active).map fun j : Nat =>
      (Sail.BitVec.addInt base ((offset + j) * 1)).toNat).Nodup := by
  simpa only [Sail.BitVec.addInt, Int.mul_one, BitVec.ofInt_add,
    BitVec.ofInt_natCast, BitVec.add_assoc] using
    byteNoDup (base + BitVec.ofInt 64 offset) n active bound

theorem partialUnique (base : BitVec 64) (offset : Int) (bound : n ≤ 256)
    (pre : done <+: (List.range' 0 n).filter active) :
    (done.map fun j : Nat => (Sail.BitVec.addInt base ((offset + j) * 1)).toNat).Nodup := by
  obtain ⟨tail, eq⟩ := pre
  have all := offsets (active := active) base offset bound
  rw [← eq, List.map_append] at all
  exact (List.pairwise_append.mp all).1

theorem faultPrefixUnique (base : BitVec 64) (offset : Int) (bound : n ≤ 256)
    (cut : (List.range' 0 n).filter active = done ++ i :: rest)
    (trace : rows = done.map fun j : Nat =>
      (some (Sail.BitVec.addInt base ((offset + j) * 1)).toNat, 1, wr)) :
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
    (∀ va, (rows.map Prod.fst).count (some va) ≤ 1) ∧
    (∀ row, rows.count row ≤ 1) ∧
    some (Sail.BitVec.addInt base ((offset + i) * 1)).toNat ∉ rows.map Prod.fst := by
  subst rows
  have all := offsets (active := active) base offset bound
  rw [cut, List.map_append, List.map_cons] at all
  obtain ⟨pre, _, disjoint⟩ := List.pairwise_append.mp all
  have head := List.pairwise_map.mp pre
  let addr := fun j : Nat => (Sail.BitVec.addInt base ((offset + j) * 1)).toNat
  let data := done.map fun j : Nat => (some (addr j), 1, wr)
  have a : data.Nodup :=
    List.pairwise_map.mpr (head.imp fun ne eq => ne (Option.some.inj (congrArg Prod.fst eq)))
  have b : (data.map Prod.fst).Nodup := by
    unfold data
    rw [List.map_map]
    exact List.pairwise_map.mpr (head.imp fun ne eq => ne (Option.some.inj eq))
  refine ⟨a, b, fun va => List.nodup_iff_count.mp b (some va), List.nodup_iff_count.mp a, ?_⟩
  rw [List.map_map]
  intro h
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp h
  have same : addr j = addr i := Option.some.inj eq
  exact disjoint _ (List.mem_map.mpr ⟨j, hj, same⟩) _ (List.mem_cons_self ..) rfl

end IsaWitness.Std.SveV1
