/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueMulAddWords
public import IsaWitness.Release.Export.FpValueQuotient

/-! A small whole result is exact even when rounding the product would lose bits.
FPCR is zero. FPSR may change and these results say nothing about it. -/
public section
namespace IsaWitness.Release.Export.FpValue

private theorem zeroValue {a : BitVec 64} (z : isDoubleZero a = true) : toRat a = 0 := by
  have h : mag a = 0 := of_decide_eq_true z
  simp [toRat, val, h]

private theorem zeroProduct {n m : BitVec 64} (z : (isDoubleZero n || isDoubleZero m) = true) :
    toRat n * toRat m = 0 := by
  rw [Bool.or_eq_true] at z
  rcases z with h | h
  · rw [zeroValue h, Rat.zero_mul]
  · rw [zeroValue h, Rat.mul_zero]

/-- For finite operands with a nonzero exact sum, only the final sum is rounded. -/
theorem doubleMulAdd_finite (a n m : BitVec 64)
    (fa : expo a ≠ 2047) (fn : expo n ≠ 2047) (fm : expo m ≠ 2047)
    (nz : toRat a + toRat n * toRat m ≠ 0) :
    doubleMulAdd a n m = nearestDouble (toRat a + toRat n * toRat m) := by
  have notBoth : (isDoubleZero a && (isDoubleZero n || isDoubleZero m)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [Bool.and_eq_true] at h
    obtain ⟨za, zp⟩ := h
    exact nz (by rw [zeroValue za, zeroProduct zp, Rat.zero_add])
  simp [doubleMulAdd, isNaN, isInf, fa, fn, fm, notBoth, nz]

/-- For doubles holding whole numbers, a nonzero sum of magnitude at most 2^53 is exact.
There is no size restriction on the intermediate product. -/
theorem doubleMulAdd_whole (a n m : BitVec 64) (x y z : Int)
    (fa : expo a ≠ 2047) (fn : expo n ≠ 2047) (fm : expo m ≠ 2047)
    (ha : toRat a = x) (hn : toRat n = y) (hm : toRat m = z)
    (nz : y * z + x ≠ 0) (small : (y * z + x).natAbs ≤ 2^53) :
    doubleMulAdd a n m = doubleOfInt (y * z + x) ∧
    expo (doubleMulAdd a n m) ≠ 2047 ∧
    toRat (doubleMulAdd a n m) = ((y * z + x : Int) : Rat) := by
  have sum : toRat a + toRat n * toRat m = ((y * z + x : Int) : Rat) := by
    rw [ha, hn, hm, Rat.intCast_add, Rat.intCast_mul, Rat.add_comm]
  have nonzero : toRat a + toRat n * toRat m ≠ 0 := by
    rw [sum]
    intro h
    apply nz
    rw [← Rat.floor_intCast (y * z + x), h]
    rfl
  have bits : doubleMulAdd a n m = doubleOfInt (y * z + x) := by
    rw [doubleMulAdd_finite a n m fa fn fm nonzero, sum]
    rfl
  obtain ⟨finite, exactValue, _⟩ := whole_double _ small
  rw [bits]
  exact ⟨rfl, finite, exactValue⟩

/-- Converting integers of magnitude at most 2^53 preserves each input and the small nonzero result. -/
theorem doubleMulAdd_ofInt (a n m : Int)
    (ha : a.natAbs ≤ 2^53) (hn : n.natAbs ≤ 2^53) (hm : m.natAbs ≤ 2^53)
    (nz : n * m + a ≠ 0) (small : (n * m + a).natAbs ≤ 2^53) :
    doubleMulAdd (doubleOfInt a) (doubleOfInt n) (doubleOfInt m) = doubleOfInt (n * m + a) := by
  obtain ⟨fa, va, _⟩ := whole_double a ha
  obtain ⟨fn, vn, _⟩ := whole_double n hn
  obtain ⟨fm, vm, _⟩ := whole_double m hm
  exact (doubleMulAdd_whole _ _ _ a n m fa fn fm va vn vm nz small).1

/-- With finite operands and a nonzero exact product, adding either zero gives ordinary multiplication. -/
theorem doubleMulAdd_zero (a n m : BitVec 64)
    (fa : expo a ≠ 2047) (fn : expo n ≠ 2047) (fm : expo m ≠ 2047)
    (za : isDoubleZero a = true) (nz : toRat n * toRat m ≠ 0) :
    doubleMulAdd a n m = doubleMul n m := by
  have nonzero : toRat a + toRat n * toRat m ≠ 0 := by
    rw [zeroValue za, Rat.zero_add]
    exact nz
  have zp : (isDoubleZero n || isDoubleZero m) = false :=
    Bool.eq_false_iff.mpr fun h => nz (zeroProduct h)
  rw [doubleMulAdd_finite a n m fa fn fm nonzero, zeroValue za, Rat.zero_add]
  simp [doubleMul, isNaN, isInf, fn, fm, zp]

end IsaWitness.Release.Export.FpValue
end
