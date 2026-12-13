module
public import IsaWitness.ModelIface.Core.P.SetCopy.Pstate
public import IsaWitness.ModelIface.Core.P.SetCopy.Field
public import IsaWitness.ModelIface.Core.P.SetCopy.Vec
public import IsaWitness.ModelIface.Core.P.SetCopy.Bank
public import IsaWitness.ModelIface.Core.P.SetCopy.Z
public section
/-! # IsaWitness.ModelIface.Core.P.SetCopy.Footprint (private)

`SetCopyFootprintLaw`: a register write's footprint follows from `RegSetCopy`, for every register.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.ModelIface
set_option maxHeartbeats 20000000

namespace IsaWitness.ModelIface.Core.P

theorem copy_comm (l l' : Loc) (x y d : Regs) (h : l.bit ≠ l'.bit) :
    l.copy x (l'.copy y d) = l'.copy y (l.copy x d) := by
  match l with
  | .gpr a => exact copy_comm_gpr a l' x y d h
  | .nzcv => exact copy_comm_nzcv l' x y d h
  | .pstate a => exact copy_comm_pstate a l' x y d h
  | .z a => exact copy_comm_z a l' x y d h
  | .vlow a => exact copy_comm_vlow a l' x y d h
  | .p a => exact copy_comm_p a l' x y d h
  | .field a => exact copy_comm_field a l' x y d h
  | .bBitVec_32 a => exact copy_comm_bBitVec_32 a l' x y d h
  | .bVector_BitVec_32_16 a => exact copy_comm_bVector_BitVec_32_16 a l' x y d h
  | .bVector_BitVec_32_4 a => exact copy_comm_bVector_BitVec_32_4 a l' x y d h
  | .bVector_BitVec_64_32 a => exact copy_comm_bVector_BitVec_64_32 a l' x y d h
  | .bBitVec_64 a => exact copy_comm_bBitVec_64 a l' x y d h
  | .bVector_BitVec_64_16 a => exact copy_comm_bVector_BitVec_64_16 a l' x y d h
  | .bVector_BitVec_64_4 a => exact copy_comm_bVector_BitVec_64_4 a l' x y d h
  | .bVector_BitVec_32_31 a => exact copy_comm_bVector_BitVec_32_31 a l' x y d h
  | .bBool a => exact copy_comm_bBool a l' x y d h
  | .bInt a => exact copy_comm_bInt a l' x y d h
  | .bBitVec_1 a => exact copy_comm_bBitVec_1 a l' x y d h
  | .bBitVec_56 a => exact copy_comm_bBitVec_56 a l' x y d h
  | .bBitVec_16 a => exact copy_comm_bBitVec_16 a l' x y d h
  | .bBitVec_4 a => exact copy_comm_bBitVec_4 a l' x y d h
  | .bBitVec_128 a => exact copy_comm_bBitVec_128 a l' x y d h
  | .bVector_Bool_32 a => exact copy_comm_bVector_Bool_32 a l' x y d h
  | .bVector_BitVec_64_64 a => exact copy_comm_bVector_BitVec_64_64 a l' x y d h
  | .bOption_InterruptID a => exact copy_comm_bOption_InterruptID a l' x y d h
  | .bBitVec_8 a => exact copy_comm_bBitVec_8 a l' x y d h
  | .bBitVec_2 a => exact copy_comm_bBitVec_2 a l' x y d h
  | .bVector_BitVec_64_7 a => exact copy_comm_bVector_BitVec_64_7 a l' x y d h
  | .bSignal a => exact copy_comm_bSignal a l' x y d h

theorem mask_testBit {ls : List Loc} {l' : Loc} (h : l' ∈ ls) :
    (maskOf ls).testBit l'.bit = true := by
  induction ls with
  | nil => cases h
  | cons a t ih =>
    simp only [maskOf, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | ht
    · simp [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · simp [Nat.testBit_or, ih ht]

theorem outside_testBit {m : Nat} {l : Loc} (h : OutsideMask m l) : m.testBit l.bit = false := by
  have := congrArg (fun n => n.testBit l.bit) h
  simpa [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_self] using this

/-- Copying `x` from `regs` survives copies of other-bit locations from any `W`. -/
theorem keep (x : Loc) (W regs : Regs) (ls : List Loc) (hne : ∀ l' ∈ ls, x.bit ≠ l'.bit) :
    x.copy regs (ls.foldr (fun l acc => l.copy W acc) regs) = ls.foldr
        (fun l acc => l.copy W acc) regs := by
  induction ls with
  | nil => exact copy_self x regs
  | cons l' t ih =>
    simp only [List.foldr_cons]
    rw [copy_comm x l' regs W _ (hne l' (List.mem_cons_self ..)),
      ih (fun l'' h => hne l'' (List.mem_cons_of_mem _ h))]

/-- The footprint of a register write follows from its inside equation. -/
theorem setCopyFootprint_holds : SetCopyFootprintLaw := by
  intro α r ls hsc v regs l hl x hx
  simp only [List.mem_singleton] at hx; subst hx
  have hne : ∀ l' ∈ ls, x.bit ≠ l'.bit := by
    intro l' hl' heq
    have h1 := mask_testBit hl'; have h2 := outside_testBit hl
    rw [← heq] at h1; simp_all
  show x.copy regs (r.set v regs) = r.set v regs
  generalize hW : r.set v regs = W
  have hsc' : W = ls.foldr (fun l acc => l.copy W acc) regs := by rw [← hW]; exact hsc v regs
  rw [hsc']
  exact keep x W regs ls hne

end IsaWitness.ModelIface.Core.P
