module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.TypedMemBounds
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak.TypedMem
set_option autoImplicit false
public section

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
    (quantities_of_halves (va := 4088#64) (n := 8) (.inr (.inr (.inr (.inl rfl)))) (by decide)).2, quantity_of_byte _⟩

end
end IsaWitness.Std.Leak.TypedMem
