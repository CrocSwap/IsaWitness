/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.DataVATraceV3
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- Each completed byte access contributes exactly one byte to the total,
independently of direction, address order, or repeated addresses. -/
public theorem sve_data_size_eq {rows : List (Option Nat × Nat × Bool)}
    (bytes : ∀ row ∈ rows, row.2.1 = 1) :
    (rows.map fun row => row.2.1).sum = rows.length := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [List.map_cons,List.sum_cons,bytes row (List.mem_cons_self ..),
      ih (fun r h => bytes r (List.mem_cons_of_mem _ h)),List.length_cons,Nat.add_comm]

/-- Direct specialization for the selected SVE read and write traces. -/
public theorem sve_data_size {rows : List (Option Nat × Nat × Bool)} {wr : Bool}
    (bound : rows.length ≤ 16)
    (access : ∀ row ∈ rows, ∃ va, row = (some va,1,wr)) :
    (rows.map fun row => row.2.1).sum ≤ 16 := by
  rw [sve_data_size_eq]
  · exact bound
  · intro row h
    obtain ⟨_,rfl⟩ := access row h
    rfl

end IsaWitness.Chip.GB10
