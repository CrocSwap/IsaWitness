/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Delta
public import IsaWitness.Std.Cycle.RegistryV2.Lookup

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

variable {K R : Type} {P : K → Type u} {s : Snapshot P R}

theorem lookup_iff {k : K} {p : P k} :
    lookup s k = some p ↔ s k = some (.enabled p) := by
  unfold lookup
  cases s k with
  | none => simp
  | some row => cases row <;> simp

variable [DecidableEq K]

theorem put_here (s : Snapshot P R) (k : K) (row : Row (P k) R) :
    put s k row k = some row := by
  simp [put]

theorem put_elsewhere {key k : K} (h : key ≠ k) (row : Row (P key) R) :
    put s key row k = s k := by
  simp [put, h]

theorem lookup_elsewhere {key k : K} (h : key ≠ k) (row : Row (P key) R) :
    lookup (put s key row) k = lookup s k := by
  unfold lookup
  rw [put_elsewhere h]

end
end IsaWitness.Std.RegistryV2
