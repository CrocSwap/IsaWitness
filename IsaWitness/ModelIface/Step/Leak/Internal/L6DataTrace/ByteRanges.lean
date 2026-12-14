/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6DataTrace.TraceBytes

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
def VaRange (w : Bool) (va : BitVec 64) (n : Nat) (b : VByte) : Prop :=
  b.1 = w ∧ ∃ i, i < n ∧ b.2 = some (va + BitVec.ofNat 64 i).toNat
private theorem toNat_add_ofNat (va : BitVec 64) (i : Nat) :
    (va + BitVec.ofNat 64 i).toNat = (va.toNat + i) % 2 ^ 64 := by
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]

theorem traceBytes_one (va : BitVec 64) (n : Nat) (w : Bool) (b : VByte) :
    b ∈ traceBytes [(some va.toNat, n, w)] ↔ VaRange w va n b := by
  obtain ⟨b1, b2⟩ := b
  simp only [traceBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
    List.mem_range,
    VaRange, toNat_add_ofNat, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, i, hi, rfl⟩
  · rintro ⟨rfl, i, hi, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

private theorem addInt_nat (va : BitVec 64) (h : Nat) : BitVec.addInt va (h : Int) = va +
  BitVec.ofNat 64 h := by
  simp [BitVec.addInt]

theorem vaRange_halves (w : Bool) (va : BitVec 64) (h : Nat) (b : VByte) :
    (VaRange w va h b ∨ VaRange w (BitVec.addInt va (h : Int)) h b) ↔ VaRange w va (h + h) b := by
  rw [addInt_nat]
  constructor
  · rintro (⟨hw, i, hi, hb⟩ | ⟨hw, i, hi, hb⟩)
    · exact ⟨hw, i, by omega, hb⟩
    · refine ⟨hw, h + i, by omega, ?_⟩
      rw [hb, BitVec.add_assoc, BitVec.ofNat_add]
  · rintro ⟨hw, i, hi, hb⟩
    by_cases hlt : i < h
    · exact .inl ⟨hw, i, hlt, hb⟩
    · refine .inr ⟨hw, i - h, by omega, ?_⟩
      rw [hb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)]

private theorem add_ofNat_zero (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := by simp

theorem vaRange_loop (w : Bool) (va : BitVec 64) (n : Nat) (hn : 1 ≤ n) (b : VByte) :
    (VaRange w va 1 b ∨ ∃ i : Int, 1 ≤ i ∧ i ≤ ((n - 1 : Nat) : Int) ∧ VaRange w (BitVec.addInt va
      i) 1 b) ↔
      VaRange w va n b := by
  constructor
  · rintro (⟨hw, i, hi, hb⟩ | ⟨i, h1, h2, hw, j, hj, hb⟩)
    · exact ⟨hw, i, by omega, hb⟩
    · refine ⟨hw, i.toNat, by omega, ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      obtain ⟨m, rfl⟩ : ∃ m : Nat, i = m := ⟨i.toNat, by omega⟩
      rw [hb]; simp [BitVec.addInt]
  · rintro ⟨hw, i, hi, hb⟩
    by_cases h0 : i = 0
    · subst h0; exact .inl ⟨hw, 0, by omega, hb⟩
    · refine .inr ⟨(i : Int), by omega, by omega, hw, 0, by omega, ?_⟩
      rw [hb, add_ofNat_zero, addInt_nat]

theorem accBytes_one (w : Bool) (va : BitVec 64) (n : Nat) (b : VByte) :
    b ∈ accBytes [(w, va, n)] ↔ VaRange w va n b := by
  obtain ⟨b1, b2⟩ := b
  simp only [accBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
    List.mem_range,
    VaRange, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; exact ⟨rfl, i, hi, rfl⟩
  · rintro ⟨rfl, i, hi, rfl⟩; exact ⟨i, hi, rfl, rfl⟩

end IsaWitness.Std.Leak
