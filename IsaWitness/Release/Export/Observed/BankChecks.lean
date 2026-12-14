/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Observed.Banks
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Release.Observed
set_option autoImplicit false
public section
variable {a b : UserRegs}

theorem Mask.preserved (m : Mask) (a : UserRegs) : m.allows a a :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Mask.arbitrary (m : Mask) (a : UserRegs) (x : Fin 31 → BitVec 64)
    (v : Fin 32 → BitVec 128) :
    m.allows a (m.assign a x v) ∧
    (∀ j : Fin 31, j.val ∈ m.xs → (m.assign a x v).gpr j = x j) ∧
    (∀ j ∈ m.vs, (m.assign a x v).vlow j = v j) := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_⟩ <;> intro j h <;> simp [assign,h]

theorem alias (dst kept : List Nat) (h : (gprs dst kept).allows a b)
    (j : Fin 31) (mem : j.val ∈ kept) : a.gpr j = b.gpr j := by
  apply h.2.1
  simp [gprs,mem]

theorem vec {vs : List (Fin 32)} (h : {a with vlow := b.vlow} = b)
    (outside : ∀ j, j ∉ vs → a.vlow j = b.vlow j) :
    (Mask.mk [] vs).allows a b := by
  have g := congrArg UserRegs.gpr h
  change a.gpr = b.gpr at g
  exact ⟨by rw [← g]; exact h, fun j _ => congrFun g j, outside⟩

end
end IsaWitness.Release.Observed
