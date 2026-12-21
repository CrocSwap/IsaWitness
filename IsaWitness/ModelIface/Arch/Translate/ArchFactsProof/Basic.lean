module
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic.Defs
import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic.Defs
import IsaWitness.ModelIface.Arch.Translate.Internal.ArchFacts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts
set_option autoImplicit false

/-- The byte formula of `updByte` (its body is not exported). -/
theorem updByte_eq (ee : Bool) (u : LeafUpdate) (k : Nat) :
    updByte ee u k = BitVec.ofNat 8 (u.new.toNat >>> (8 * (if ee then 7 - k else k))) := by
  unfold updByte; rfl

theorem get?_applyUpdate_some (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8)) (u : LeafUpdate) (x :
    Nat) :
    (applyUpdate ee m (some u)).get? x =
      if u.addr ≤ x ∧ x < u.addr + 8 then some (updByte ee u (x - u.addr)) else m.get? x := by
  have hr : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  simp only [applyUpdate, hr, List.foldl, updByte]
  rw [Std.ExtHashMap.get?_eq_getElem?]
  simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  by_cases h : u.addr ≤ x ∧ x < u.addr + 8
  · simp only [h, and_self, ↓reduceIte]
    have hk : x - u.addr = 0 ∨ x - u.addr = 1 ∨ x - u.addr = 2 ∨ x - u.addr = 3 ∨ x - u.addr = 4 ∨
        x - u.addr = 5 ∨ x - u.addr = 6 ∨ x - u.addr = 7 := by omega
    rcases hk with hk | hk | hk | hk | hk | hk | hk | hk <;>
      (have hx : x = u.addr + (x - u.addr) := by omega
       rw [hk] at hx; subst hx; simp)
  · simp only [h, ↓reduceIte, ← Std.ExtHashMap.get?_eq_getElem?]
    have h0 : ∀ i, i < 8 → u.addr + i ≠ x := fun i hi he => h ⟨by omega, by omega⟩
    have h00 : u.addr ≠ x := by simpa using h0 0 (by decide)
    simp [h00, h0 1 (by decide), h0 2 (by decide), h0 3 (by decide), h0 4 (by decide),
      h0 5 (by decide), h0 6 (by decide), h0 7 (by decide)]

theorem updateBytesFrame : UpdateBytesFrame := by
  intro ee m u x hx
  rw [get?_applyUpdate_some]
  have : ¬ (u.addr ≤ x ∧ x < u.addr + 8) := by omega
  simp only [this, ↓reduceIte]


theorem memOf_eq (s : State) : memOf s = fun a => (s.mem.get? a).getD 0 := by
  funext a; simp [memOf, Std.ExtHashMap.getD_eq_getD_getElem?]

end IsaWitness.Std.ArchFacts
