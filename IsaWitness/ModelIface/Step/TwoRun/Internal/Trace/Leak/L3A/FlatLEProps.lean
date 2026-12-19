/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.FlatLEProps.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Flat.FlatLE

@[expose] public noncomputable section

/-! # `FlatLEProps` — little-endian flat store and congruence lemmas -/

open IsaWitness.Std.Leak.FlatLE

namespace IsaWitness.ModelIface.Step.Leak.L3A
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem leStore_in (f : Nat → BitVec 8) (va n v i : Nat) (hi : i < n) :
    leStore f va n v (va + i) = BitVec.ofNat 8 (v / 256 ^ i % 256) := by
  unfold leStore
  have h : va ≤ va + i ∧ va + i < va + n := ⟨Nat.le_add_right .., by omega⟩
  simp only [h, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

theorem leStore_out (f : Nat → BitVec 8) (va n v a : Nat) (hout : a < va ∨ va + n ≤ a) :
    leStore f va n v a = f a := by
  unfold leStore
  have h : ¬(va ≤ a ∧ a < va + n) := by omega
  simp [h]

theorem leVal_congr {f g : Nat → BitVec 8} {va n : Nat}
    (h : ∀ i < n, f (va + i) = g (va + i)) : leVal f va n = leVal g va n := by
  induction n generalizing va with
  | zero => rfl
  | succ n ih =>
    rw [leVal_succ, leVal_succ]
    have h0 : f va = g va := by simpa using h 0 (by omega)
    rw [h0, ih (fun i hi => by
      have hi' := h (i + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi')]

theorem leVal_leStore (f : Nat → BitVec 8) (va n v : Nat) :
    leVal (leStore f va n v) va n = v % 256 ^ n := by
  apply leVal_digits
  intro i hi
  rw [leStore_in f va n v i hi, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

end IsaWitness.ModelIface.Step.Leak.L3A
