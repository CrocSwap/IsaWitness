/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleWords
public import IsaWitness.Release.Export.FpValueSingleUnpack
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueOperands

/-! The model chooses a signalling NaN first and preserves its sign and payload.
FPCR = 0 throughout. FPSR may change and is outside these results. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
set_option autoImplicit false
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open FpValue (BinaryFormat EveryPath bit01 everyPath_alt everyPath_bind everyPath_map everyPath_pure
  everyPath_sample everyPath_sampleTy everyPath_signal fpcr0_AH fpcr0_DN fpcr0_clear
  trapEnabled_zero)

theorem unpackWithExceptions_everyPath (a : BitVec 32) (P : ArmFull.FPType × BitVec 1 × Rat → Prop)
    (h : ∀ v : Rat, Unpacked a v → P (classOf a, BitVec.ofBool (sign a), v)) :
    EveryPath (unpackWithExceptions (real := Rat) .single a 0#64 true) P := by
  unfold unpackWithExceptions
  simp only [everyPath_bind, everyPath_sample, everyPath_pure, fpcr0_clear]
  refine (everyPath_sampleTy _ _ _ _).mpr fun _ => ?_
  intros
  exact unpackBase_everyPath a _ h

theorem finite_expo (a : BitVec 32) (n : ¬ isNaN a = true) (i : isInf a = false) : expo a ≠ 255 := by
  intro h
  unfold isNaN at n
  unfold isInf at i
  rw [h] at n i
  by_cases g : frac a = 0 <;> simp [g] at n i

theorem finite_value {a : BitVec 32} {v : Rat} (h : Unpacked a v)
    (n : ¬ isNaN a = true) (i : isInf a = false) : toRat a = v :=
  (h.finite (finite_expo a n i)).symm

theorem expo_beq (a : BitVec 32) : (expo a == 255) = decide (expo a = 255) := by
  rw [Bool.eq_iff_iff]; simp
theorem frac_beq (a : BitVec 32) : (frac a == 0) = decide (frac a = 0) := by
  rw [Bool.eq_iff_iff]; simp
theorem frac_bne (a : BitVec 32) : (frac a != 0) = !decide (frac a = 0) := by rw [bne, frac_beq]
theorem classOf_snan (a : BitVec 32) : (classOf a == .FPType_SNaN) = isSNaN a := by
  unfold classOf isSNaN isNaN
  rw [expo_beq, frac_bne]
  by_cases h0 : expo a = 0 <;> by_cases h1 : frac a = 0 <;> by_cases h2 : expo a = 255 <;>
    cases h3 : a.getLsbD 22 <;> simp [h0, h1, h2] <;> first | rfl | omega | decide
theorem classOf_qnan (a : BitVec 32) : (classOf a == .FPType_QNaN) = (isNaN a && !isSNaN a) := by
  unfold classOf isSNaN isNaN
  rw [expo_beq, frac_bne]
  by_cases h0 : expo a = 0 <;> by_cases h1 : frac a = 0 <;> by_cases h2 : expo a = 255 <;>
    cases h3 : a.getLsbD 22 <;> simp [h0, h1, h2] <;> first | rfl | omega | decide
theorem classOf_inf (a : BitVec 32) : (classOf a == .FPType_Infinity) = isInf a := by
  unfold classOf isInf
  rw [expo_beq, frac_beq]
  by_cases h0 : expo a = 0 <;> by_cases h1 : frac a = 0 <;> by_cases h2 : expo a = 255 <;>
    cases h3 : a.getLsbD 22 <;> simp [h0, h1, h2] <;> first | rfl | omega | decide
theorem mag_zero (a : BitVec 32) : mag a = 0 ↔ expo a = 0 ∧ frac a = 0 := by
  unfold mag
  split
  · simp [*]
  · have := Nat.two_pow_pos (expo a - 1)
    constructor
    · intro h; rcases Nat.mul_eq_zero.mp h with h | h <;> omega
    · intro h; omega
theorem classOf_zero (a : BitVec 32) : (classOf a == .FPType_Zero) = decide (mag a = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mag_zero]
  unfold classOf
  by_cases h0 : expo a = 0 <;> by_cases h1 : frac a = 0 <;> by_cases h2 : expo a = 255 <;>
    cases h3 : a.getLsbD 22 <;> simp [h0, h1, h2] <;> first | rfl | omega | decide

theorem quiet_eq (a : BitVec 32) :
    Sail.BitVec.update a (Format.single.fractionBits - 1).toNat (ArmFull.Functions.Bit 1#1) = quiet a := by
  have c : ∀ i, i < 32 → quietBit.getLsbD i = decide (i = 22) := by decide
  have c1 : ∀ i, i < 32 →
      (BitVec.zeroExtend 32 (BitVec.allOnes 1) <<< 22 : BitVec 32).getLsbD i = decide (i = 22) := by decide
  have c2 : ∀ i, i < 32 →
      (BitVec.zeroExtend 32 1#1 <<< 22 : BitVec 32).getLsbD i = decide (i = 22) := by decide
  change Sail.BitVec.update a 22 1#1 = _
  change (~~~(BitVec.zeroExtend 32 (BitVec.allOnes 1) <<< 22) &&& a) ||| (BitVec.zeroExtend 32 1#1 <<< 22) = _
  unfold quiet
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, c i hi, c1 i hi, c2 i hi,
    decide_eq_true hi]
  by_cases h : i = 22 <;> simp [h]

theorem processNaNs_everyPath (a b : BitVec 32) (P : Bool × BitVec 32 → Prop)
    (h : P (if isSNaN a then (true, quiet a) else if isSNaN b then (true, quiet b)
      else if isNaN a then (true, a) else if isNaN b then (true, b) else (false, 0#32))) :
    EveryPath (processNaNs .single (classOf a) (classOf b) a b 0#64 true) P := by
  unfold processNaNs processNaN
  simp only [everyPath_bind, everyPath_sample, everyPath_alt, everyPath_pure, everyPath_map,
    fpcr0_AH, fpcr0_DN, bit01, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ite_false, ite_true, classOf_snan, classOf_qnan, quiet_eq]
  intros
  cases sa : isSNaN a <;> cases sb : isSNaN b <;> cases na : isNaN a <;> cases nb : isNaN b <;>
    simp only [sa, sb, na, nb, Bool.false_eq_true, ite_false, ite_true, dite_true, dite_false,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      everyPath_bind, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and] at h ⊢ <;> exact h

theorem selectNaN_everyPath (a b : BitVec 32) (P : Bool × BitVec 32 → Prop)
    (nan : (isNaN a || isNaN b) = true → P (true, selectNaN a b))
    (num : ¬ isNaN a = true → ¬ isNaN b = true → P (false, 0#32)) :
    EveryPath (processNaNs .single (classOf a) (classOf b) a b 0#64 true) P := by
  apply processNaNs_everyPath
  by_cases h : (isNaN a || isNaN b) = true
  · have hn := nan h
    by_cases sa : isSNaN a = true
    · simpa only [selectNaN, sa, ite_true] using hn
    by_cases sb : isSNaN b = true
    · simpa only [selectNaN, sa, sb, Bool.false_eq_true, ite_false, ite_true] using hn
    by_cases na : isNaN a = true
    · simpa only [selectNaN, sa, sb, na, Bool.false_eq_true, ite_false, ite_true] using hn
    have nb : isNaN b = true := by simpa [na] using h
    simpa only [selectNaN, sa, sb, na, nb, Bool.false_eq_true, ite_false, ite_true] using hn
  simp only [Bool.or_eq_true, not_or] at h
  simp only [isSNaN, h.1, h.2,
    Bool.false_and, Bool.false_eq_true, ite_false]
  exact num h.1 h.2

theorem processDenorms_everyPath (s t) (P : Unit → Prop) :
    EveryPath (processDenorms .single s t 0#64) P ↔ P () := by
  unfold processDenorms
  simp only [everyPath_bind, everyPath_alt, everyPath_pure, fpcr0_AH, bit01, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ite_false, forall_const]
theorem defaultNaN_everyPath (P : BitVec 32 → Prop) :
    EveryPath (Forms.ScalarFP.defaultNaN .single 0#64) P ↔ P defaultNaN := by
  unfold Forms.ScalarFP.defaultNaN
  simp only [everyPath_bind, everyPath_alt, everyPath_pure, fpcr0_AH, ite_self, forall_const]
  exact Iff.rfl
theorem castWidth32 (x : BitVec 32) :
    (Sail.BitVec.castWidth (n := Format.single.bits) (m := Format.single.bits) x) = x :=
  Sail.BitVec.castWidth_eq x

theorem zero_pack (s : Bool) : zero Format.single (BitVec.ofBool s) = pack32 s 0 := by cases s <;> rfl

theorem inf_pack_signed (s : Bool) :
    infinity Format.single (BitVec.ofBool s) = pack32 s BinaryFormat.single.top := by cases s <;> rfl

end IsaWitness.Release.Export.FpValueSingle
end
