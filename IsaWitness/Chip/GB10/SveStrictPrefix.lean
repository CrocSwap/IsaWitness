/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SveDataSize

open ArmFull IsaWitness.Std IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- A failing lane consumes one of the active slots, so the completed
list is shorter than the lane count even for a full predicate. -/
public theorem sve_strict_prefix {n : Nat} {active : Nat → Bool} {done rest : List Nat} {i : Nat}
    (cut : (List.range' 0 n).filter active = done ++ i :: rest) : done.length < n := by
  have h := List.length_filter_le active (List.range' 0 n)
  rw [cut,List.length_append,List.length_cons,List.length_range'] at h
  omega

public theorem sve_gb10_lanes {r : Regs} (matched : MatchesChipFull gb10 r)
    {width : Nat} (valid : width ∈ [8,16,32,64]) :
    Sail.Int.toNatChecked (Int.ediv (SimdLength.lengthAt r).toNat width) ≤ 16 := by
  rw [gb10_sve_length matched]
  simp at valid
  rcases valid with rfl | rfl | rfl | rfl <;> decide

/-- Applies to either direction and to both addressing modes. The failed
byte is absent from the completed trace and at most 15 bytes precede it. -/
public theorem sve_fault_byte_bound {n : Nat} {active : Nat → Bool}
    {done rest : List Nat} {i : Nat} (bound : n ≤ 16)
    (cut : (List.range' 0 n).filter active = done ++ i :: rest)
    {rows : List (Option Nat × Nat × Bool)} {addr : Nat → Nat} {wr : Bool}
    (trace : rows = done.map (fun j => (some (addr j),1,wr))) :
    rows.length ≤ 15 ∧ (rows.map fun row => row.2.1).sum ≤ 15 := by
  have len : rows.length ≤ 15 := by
    rw [trace,List.length_map]
    have lt := sve_strict_prefix cut
    omega
  refine ⟨len,?_⟩
  rw [sve_data_size_eq]
  · exact len
  · intro row h
    rw [trace] at h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl

end IsaWitness.Chip.GB10
