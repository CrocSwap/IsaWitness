/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValueSingleProduct
public import IsaWitness.Release.Export.FpValueSum
public import IsaWitness.Release.Export.FpValueProduct
public import IsaWitness.Forms.Export.InstructionFacts.ScalarFP.Data6

/-! Single-precision fused arithmetic with one rounding, using Rat at FPCR zero and leaving FPSR open. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValueSingle
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open _root_.IsaWitness.Release.Export.FpValue (EveryPath everyPath_bind everyPath_sample
  everyPath_alt everyPath_pure everyPath_map everyPath_signal everyPath_refine everyPath_ite
  everyPath_dite fpcr0_AH fpcr0_DN bit01 trapEnabled_zero ofBool_xor ofBool_zero ofBool_one
  ofBool_beq fpcr0_clear tie_not_down model_add model_mul model_eq real_zero)
set_option autoImplicit false
set_option maxHeartbeats 3500000

/-- Round a + n * m once, to nearest with ties to even.
Take signalling NaNs first, then quiet NaNs, in a, n, m order within each group.
A quiet NaN addend with infinity times zero gives the default NaN.
An exact zero is negative only when both terms are negative zeros. -/
def floatMulAdd (a n m : BitVec 32) : BitVec 32 :=
  let badProduct := isInf n && isFloatZero m || isFloatZero n && isInf m
  let infP := isInf n || isInf m
  let zeroP := isFloatZero n || isFloatZero m
  let signP := sign n != sign m
  if isNaN a || isNaN n || isNaN m then
    if isNaN a && !isSNaN a && badProduct then defaultNaN
    else if isSNaN a then quiet a
    else if isSNaN n then quiet n
    else if isSNaN m then quiet m
    else if isNaN a then a
    else if isNaN n then n
    else m
  else if badProduct || (isInf a && infP && sign a != signP) then defaultNaN
  else if isInf a && !sign a || infP && !signP then 0x7F800000
  else if isInf a && sign a || infP && signP then 0xFF800000
  else if isFloatZero a && zeroP && sign a == signP then pack32 (sign a) 0
  else
    let x := toRat a + toRat n * toRat m
    if x = 0 then 0#32 else nearestFloat x

/- Before arithmetic, negA flips a and negN flips n, in that order, even for NaNs and zeros. -/

/-- FMADD computes a + n * m. -/
def floatFMADD (a n m : BitVec 32) := floatMulAdd a n m

/-- FMSUB computes a - n * m by negating n. -/
def floatFMSUB (a n m : BitVec 32) := floatMulAdd a (floatNeg n) m

/-- FNMADD computes -a - n * m by negating a and n. -/
def floatFNMADD (a n m : BitVec 32) := floatMulAdd (floatNeg a) (floatNeg n) m

/-- FNMSUB computes -a + n * m by negating a. -/
def floatFNMSUB (a n m : BitVec 32) := floatMulAdd (floatNeg a) n m

private theorem process3 (a n m : BitVec 32) (P : Bool × BitVec 32 → Prop)
    (h : P (if isSNaN a then (true, quiet a) else if isSNaN n then (true, quiet n)
      else if isSNaN m then (true, quiet m) else if isNaN a then (true, a)
      else if isNaN n then (true, n) else if isNaN m then (true, m) else (false, 0#32))) :
    EveryPath (processNaNs3 .single (classOf a) (classOf n) (classOf m) a n m 0#64 true) P := by
  unfold processNaNs3 processNaN
  simp only [everyPath_bind, everyPath_sample, everyPath_alt, everyPath_pure, everyPath_map,
    fpcr0_AH, fpcr0_DN, bit01, Bool.and_false, Bool.false_and, Bool.false_eq_true,
    ite_false, ite_true, classOf_snan, classOf_qnan, quiet_eq]
  intros
  cases sa : isSNaN a <;> cases sn : isSNaN n <;> cases sm : isSNaN m <;>
    simp only [sa, sn, sm, Bool.false_eq_true, ite_false, ite_true, dite_true, dite_false,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      everyPath_bind, everyPath_pure, everyPath_signal, trapEnabled_zero, true_and] at h ⊢ <;> try exact h
  cases na : isNaN a <;> cases nn : isNaN n <;> cases nm : isNaN m <;>
    simp only [na, nn, nm, Bool.false_eq_true, ite_false, ite_true, dite_true, dite_false,
      everyPath_bind, everyPath_pure] at h ⊢ <;> exact h

private theorem select3 (a n m : BitVec 32) (P : Bool × BitVec 32 → Prop)
    (nan : (isNaN a || isNaN n || isNaN m) = true →
      P (true, if isSNaN a then quiet a else if isSNaN n then quiet n else if isSNaN m then quiet m
        else if isNaN a then a else if isNaN n then n else m))
    (num : ¬ isNaN a = true → ¬ isNaN n = true → ¬ isNaN m = true → P (false, 0#32)) :
    EveryPath (processNaNs3 .single (classOf a) (classOf n) (classOf m) a n m 0#64 true) P := by
  apply process3
  by_cases h : (isNaN a || isNaN n || isNaN m) = true
  · have hn := nan h
    by_cases sa : isSNaN a = true
    · simpa only [sa, ite_true] using hn
    by_cases sn : isSNaN n = true
    · simpa only [sa, sn, Bool.false_eq_true, ite_false, ite_true] using hn
    by_cases sm : isSNaN m = true
    · simpa only [sa, sn, sm, Bool.false_eq_true, ite_false, ite_true] using hn
    by_cases na : isNaN a = true
    · simpa only [sa, sn, sm, na, Bool.false_eq_true, ite_false, ite_true] using hn
    by_cases nn : isNaN n = true
    · simpa only [sa, sn, sm, na, nn, Bool.false_eq_true, ite_false, ite_true] using hn
    have nm : isNaN m = true := by simpa [na, nn] using h
    simpa only [sa, sn, sm, na, nn, nm, Bool.false_eq_true, ite_false, ite_true] using hn
  simp only [Bool.or_eq_true, not_or] at h
  simp only [isSNaN, h.1.1, h.1.2, h.2, Bool.false_and, Bool.false_eq_true, ite_false]
  exact num h.1.1 h.1.2 h.2

private theorem denorms3 (s t u) (P : Unit → Prop) :
    EveryPath (processDenorms3 .single s t u 0#64) P ↔ P () := by
  unfold processDenorms3
  simp only [everyPath_bind, everyPath_alt, everyPath_pure, fpcr0_AH, bit01, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ite_false, forall_const]

private theorem bothCases (c p : Prop) : ((c → p) ∧ (¬ c → p)) ↔ p :=
  ⟨fun h => Classical.byCases h.1 h.2, fun h => ⟨fun _ => h, fun _ => h⟩⟩

private theorem signs_ne (s t : Bool) : (BitVec.ofBool s != BitVec.ofBool t) = (s != t) := by
  cases s <;> cases t <;> rfl

private theorem zero_class (x : BitVec 32) : (classOf x == .FPType_Zero) = isFloatZero x :=
  classOf_zero x

/-- Every model path gives the same 32 bits, including the selected NaN and the sign of zero. -/
theorem floatMulAdd_everyPath (a n m : BitVec 32) :
    EveryPath (fpMulAdd (real := Rat) .single a n m 0#64 true) (· = floatMulAdd a n m) := by
  unfold fpMulAdd fpMulAddPrefix
  simp only [everyPath_bind, everyPath_sample, everyPath_map]
  intros
  unfold fpMulAddBody
  simp only [everyPath_bind]
  refine everyPath_refine _ _ _ (unpackWithExceptions_everyPath a _ fun va ha hca => ?_)
  refine everyPath_refine _ _ _ (unpackWithExceptions_everyPath n _ fun vn hn hcn => ?_)
  refine everyPath_refine _ _ _ (unpackWithExceptions_everyPath m _ fun vm hm hcm => ?_)
  refine everyPath_refine _ _ _ (select3 a n m _ ?_ ?_)
  · intro h _
    simp only [everyPath_alt, everyPath_pure, fpcr0_AH, bit01, Bool.and_false, Bool.not_false,
      ite_true, classOf_qnan, classOf_inf, zero_class, Bool.not_true, Bool.false_eq_true,
      dite_false, forall_const]
    simp only [everyPath_ite, everyPath_bind, everyPath_map, everyPath_signal,
      trapEnabled_zero, true_and, castWidth32, everyPath_pure]
    unfold floatMulAdd
    rw [ite_eq_left h]
    constructor
    · intro e
      refine (defaultNaN_everyPath _).mpr ?_
      rw [ite_eq_left e]
    · intro e
      rw [ite_eq_right e]
  intro na nn nm hnum
  simp only [everyPath_alt, everyPath_pure, fpcr0_AH, bit01, Bool.and_false, Bool.not_false,
    ite_true, classOf_qnan, na, Bool.false_and, Bool.false_eq_true, ite_false, dite_true,
    forall_const, everyPath_bind, classOf_inf, zero_class, ofBool_xor, signs_ne, ofBool_zero, ofBool_one, ofBool_beq,
    fpcr0_clear, show rounding 0#64 = .FPRounding_TIEEVEN from rfl,
    tie_not_down, model_add, model_mul, model_eq, real_zero]
  simp only [everyPath_ite, everyPath_dite, everyPath_bind, everyPath_map, everyPath_pure,
    everyPath_signal, trapEnabled_zero, true_and, castWidth32, denorms3, bothCases]
  have no : ¬ (isNaN a || isNaN n || isNaN m) = true := by simp [na, nn, nm]
  refine ⟨fun h => ?_, fun h => ⟨fun hp => ?_, fun hp => ⟨fun hn' => ?_, fun hn' =>
    ⟨fun hz => ?_, fun hz => ⟨fun he => ?_, fun he => ?_⟩⟩⟩⟩⟩
  · refine (defaultNaN_everyPath _).mpr ?_
    unfold floatMulAdd
    rw [ite_eq_right no, ite_eq_left h]
  · unfold floatMulAdd
    rw [ite_eq_right no, ite_eq_right h, ite_eq_left hp]
    rfl
  · unfold floatMulAdd
    rw [ite_eq_right no, ite_eq_right h, ite_eq_right hp, ite_eq_left hn']
    rfl
  · unfold floatMulAdd
    rw [ite_eq_right no, ite_eq_right h, ite_eq_right hp, ite_eq_right hn', ite_eq_left hz]
    exact zero_pack _
  all_goals
    have ii : isInf a = false ∧ isInf n = false ∧ isInf m = false := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hp hn'
      grind
    have ea := finite_value ha na ii.1
    have en := finite_value hn nn ii.2.1
    have em := finite_value hm nm ii.2.2
  · have eq : va + vn * vm = 0 := of_decide_eq_true he
    unfold floatMulAdd
    rw [ite_eq_right no, ite_eq_right h, ite_eq_right hp, ite_eq_right hn', ite_eq_right hz]
    simp only [ea, en, em, ite_eq_left eq]
    rfl
  · refine (roundFloat_everyPath _ _).mono fun r hr => ?_
    have nz : ¬ va + vn * vm = 0 := fun e => he (decide_eq_true e)
    unfold floatMulAdd
    rw [ite_eq_right no, ite_eq_right h, ite_eq_right hp, ite_eq_right hn', ite_eq_right hz]
    simp only [ea, en, em, ite_eq_right nz]
    exact hr

end IsaWitness.Release.Export.FpValueSingle
end
