/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots

/-! # D391 SysIssBits: slices of Sail subrange updates -/

open Sail ArmFull ArmFull.Functions
namespace IsaWitness.ModelIface.Step.SysSyndrome
set_option autoImplicit false

public section

private theorem extractLsb'_updateSubrange'_self {w : Nat} (x : BitVec w) (st len : Nat) (y :
    BitVec len)
    (h : st + len ≤ w) : (Sail.BitVec.updateSubrange' x st len y).extractLsb' st len = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    BitVec.zeroExtend_eq_setWidth, hi, decide_true]
  have h1 : st + i < w := by omega
  have h2 : ¬ (st + i < st) := by omega
  have h3 : st + i - st = i := by omega
  have h4 : i < w := by omega
  simp [h1, h2, h3, hi, h4]

private theorem extractLsb'_updateSubrange'_of_disjoint {w : Nat} (x : BitVec w) (st len a b : Nat)
    (y : BitVec len)
    (h : a + b ≤ st ∨ st + len ≤ a) :
    (Sail.BitVec.updateSubrange' x st len y).extractLsb' a b = x.extractLsb' a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange', BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    BitVec.zeroExtend_eq_setWidth, hi, decide_true]
  by_cases hw : a + i < w
  · have hy : ∀ k, len ≤ k → y.getLsbD k = false := fun k hk => BitVec.getLsbD_of_ge y k hk
    by_cases hA : a + i < st
    · simp [hw, hA]
    · have hC : len ≤ a + i - st := by omega
      simp [hw, hA, hy _ hC]
      exact fun _ => Or.inr hC
  · have hx := BitVec.getLsbD_of_ge x (a + i) (by omega)
    simp [hw, hx]

private theorem extractLsb'_updateSubrange_self {w : Nat} (x : BitVec w) (hi lo : Nat) (y : BitVec
    (hi - lo + 1))
    (h : hi < w) (hl : lo ≤ hi) : (Sail.BitVec.updateSubrange x hi lo y).extractLsb' lo (hi - lo +
        1) = y :=
  extractLsb'_updateSubrange'_self x lo (hi - lo + 1) y (by omega)

private theorem extractLsb'_updateSubrange_of_disjoint {w : Nat} (x : BitVec w) (hi lo a b : Nat)
    (y : BitVec (hi - lo + 1))
    (hl : lo ≤ hi) (h : a + b ≤ lo ∨ hi < a) :
    (Sail.BitVec.updateSubrange x hi lo y).extractLsb' a b = x.extractLsb' a b :=
  extractLsb'_updateSubrange'_of_disjoint x lo (hi - lo + 1) a b y (by omega)

private theorem extractLsb'_update_of_disjoint {w : Nat} (x : BitVec w) (n a b : Nat) (c : BitVec 1)
    (h : a + b ≤ n ∨ n < a) : (Sail.BitVec.update x n c).extractLsb' a b = x.extractLsb' a b :=
  extractLsb'_updateSubrange'_of_disjoint x n 1 a b c (by omega)

private theorem extractLsb'_update_self {w : Nat} (x : BitVec w) (n : Nat) (c : BitVec 1) (h : n <
    w) :
    (Sail.BitVec.update x n c).extractLsb' n 1 = c :=
  extractLsb'_updateSubrange'_self x n 1 c (by omega)

private theorem ofBoolListBE_access (instr : BitVec 32) :
    (BitVec.ofBoolListBE (List.map (fun x : BitVec 1 => x[0]) [BitVec.ofBool instr[21]!]))[0] =
        instr[21] := by
  simp

/-- The syndrome the model forms for a trapped MSR/MRS (class 0x18) from the live instruction word.
    -/
theorem sysIss_fields (r : BitVec 25) (instr : BitVec 32) :
    let bits := Sail.BitVec.updateSubrange r 21 20 (Sail.BitVec.extractLsb instr 20 19)
    let bits := Sail.BitVec.updateSubrange bits 19 17 (Sail.BitVec.extractLsb instr 7 5)
    let bits := Sail.BitVec.updateSubrange bits 16 14 (Sail.BitVec.extractLsb instr 18 16)
    let bits := Sail.BitVec.updateSubrange bits 13 10 (Sail.BitVec.extractLsb instr 15 12)
    let bits := Sail.BitVec.updateSubrange bits 9 5 (Sail.BitVec.extractLsb instr 4 0)
    let bits := Sail.BitVec.updateSubrange bits 4 1 (Sail.BitVec.extractLsb instr 11 8)
    let bits := BitVec.update bits 0 (Bit (BitVec.setWidth 1 (BitVec.join1 [BitVec.access instr
        21])))
    bits.extractLsb' 20 2 = instr.extractLsb' 19 2 ∧ bits.extractLsb' 17 3 = instr.extractLsb' 5 3 ∧
      bits.extractLsb' 14 3 = instr.extractLsb' 16 3 ∧ bits.extractLsb' 10 4 = instr.extractLsb' 12
          4 ∧
      bits.extractLsb' 5 5 = instr.extractLsb' 0 5 ∧ bits.extractLsb' 1 4 = instr.extractLsb' 8 4 ∧
      bits.extractLsb' 0 1 = instr.extractLsb' 21 1 := by
  intro bits1 bits2 bits3 bits4 bits5 bits6 bits7
  have hb : Bit (BitVec.setWidth 1 (BitVec.join1 [BitVec.access instr 21])) = instr.extractLsb' 21
      1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [Bit, Sail.BitVec.access, Sail.BitVec.join1]
    first
    | exact ofBoolListBE_access instr
    | simp [BitVec.ofBoolListBE]
    | rw [ofBoolListBE_access]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (extractLsb'_update_of_disjoint bits6 0 20 2 _ (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits5 4 1 20 2 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits4 9 5 20 2 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits3 13 10 20 2 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits2 16 14 20 2 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits1 19 17 20 2 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_self r 21 20 _ (by omega) (by omega))))))))
  · exact (extractLsb'_update_of_disjoint bits6 0 17 3 _ (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits5 4 1 17 3 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits4 9 5 17 3 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits3 13 10 17 3 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits2 16 14 17 3 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_self bits1 19 17 _ (by omega) (by omega)))))))
  · exact (extractLsb'_update_of_disjoint bits6 0 14 3 _ (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits5 4 1 14 3 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits4 9 5 14 3 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits3 13 10 14 3 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_self bits2 16 14 _ (by omega) (by omega))))))
  · exact (extractLsb'_update_of_disjoint bits6 0 10 4 _ (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits5 4 1 10 4 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits4 9 5 10 4 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_self bits3 13 10 _ (by omega) (by omega)))))
  · exact (extractLsb'_update_of_disjoint bits6 0 5 5 _ (by omega)).trans
        ((extractLsb'_updateSubrange_of_disjoint bits5 4 1 5 5 _ (by omega) (by omega)).trans
        ((extractLsb'_updateSubrange_self bits4 9 5 _ (by omega) (by omega))))
  · exact (extractLsb'_update_of_disjoint bits6 0 1 4 _ (by omega)).trans
        ((extractLsb'_updateSubrange_self bits5 4 1 _ (by omega) (by omega)))
  · exact (extractLsb'_update_self bits6 0 _ (by omega)).trans hb

end
end IsaWitness.ModelIface.Step.SysSyndrome
