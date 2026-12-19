/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemBounds

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]
theorem quantity_of_byte (va : BitVec 64) : inQuantity16 va 1 :=
  inQuantity16_of (by omega) (by decide)

theorem quantities_of_halves {va : BitVec 64} {n : Nat} (width : SizeOK n)
    (align : va.toNat % n = 0) :
    inQuantity16 va n ∧ inQuantity16 (BitVec.addInt va (n : Int)) n := by
  have add : BitVec.addInt va (n : Int) = va + BitVec.ofNat 64 n := by
    simp [BitVec.addInt]
  rw [add]
  have lo := (size_bounds width).1
  constructor
  · apply inQuantity16_of _ lo
    rcases width with rfl | rfl | rfl | rfl | rfl <;> omega
  · apply inQuantity16_of _ lo
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    rcases width with rfl | rfl | rfl | rfl | rfl <;> omega

theorem quantity_split_sat :
    inQuantity16 4088#64 8 ∧ inQuantity16 4096#64 8 ∧ inQuantity16 4095#64 1 :=
  ⟨(quantities_of_halves (va := 4088#64) (n := 8) (.inr (.inr (.inr (.inl rfl)))) (by decide)).1,
    (quantities_of_halves (va := 4088#64) (n := 8) (.inr (.inr (.inr (.inl rfl)))) (by decide)).2,
      quantity_of_byte _⟩

variable {va : BitVec 64} {n : Nat}
theorem aligned_mod (width : SizeOK n) (h : IsAligned__1 va n = true) :
    va.toNat % n = 0 := by
  cases hx : isAligned va n
  · rw [isAligned1_false va n width hx] at h; cases h
  · exact beq_iff_eq.mp hx

theorem full_quantity {p : Bool} (width : SizeOK n)
    (al : IsAligned__1 va (if p then (Int.toNatChecked ((n : Int).ediv 2) : Int) else (n : Int)) =
      true)
    (np : ¬(p && IsAligned__1 va (if p then (Int.toNatChecked ((n : Int).ediv 2) : Int) else (n :
      Int))) = true) :
    inQuantity16 va n := by
  rw [al, Bool.and_true] at np
  rw [ite_eq_right np] at al
  exact inQuantity16_of_aligned width (beq_iff_eq.mpr (aligned_mod width al))

theorem pair_quantities {p : Bool} (hp : p = true → n = 8 ∨ n = 16)
    (h : (p && IsAligned__1 va (if p then (Int.toNatChecked ((n : Int).ediv 2) : Int) else (n :
      Int))) = true) :
    let k := Int.toNatChecked ((n : Int).ediv 2)
    SizeOK k ∧ inQuantity16 va k ∧ inQuantity16 (BitVec.addInt va k) k := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  rw [ite_eq_left h1] at h2
  have hw : SizeOK (Int.toNatChecked ((n : Int).ediv 2)) := by
    unfold SizeOK
    rcases hp h1 with rfl | rfl <;> decide
  exact ⟨hw,quantities_of_halves hw (aligned_mod hw h2)⟩

theorem ordered_alignment {p : Bool} (width : SizeOK n) (hp : p = true → n = 8 ∨ n = 16)
    (h : isAligned va n = true) :
    IsAligned__1 va (if p then (Int.toNatChecked ((n : Int).ediv 2) : Int) else (n : Int)) = true :=
      by
  apply readAlignment width hp
  cases p
  · exact h
  · unfold isAligned at h ⊢
    simp only [beq_iff_eq, ↓reduceIte] at h ⊢
    rcases hp rfl with rfl | rfl <;> omega

end IsaWitness.Std.Leak.TypedMem
