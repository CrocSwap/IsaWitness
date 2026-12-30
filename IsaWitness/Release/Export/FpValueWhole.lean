/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
public import IsaWitness.Release.Export.FpValueWholeUse

/-! All five modes round a double to a whole number, with either setting for reporting inexactness.
FPCR is zero. FPSR may change and the theorem says nothing about it. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP

-- An exact finite magnitude lies at the lower end of its interval on the grid.
private theorem floor_code (f : BinaryFormat) (k q c : Nat) (z : Rat)
    (lo : k = 0 ∨ f.base ≤ q) (hi : q < 2 * f.base)
    (fl : z.floor = (q : Int)) (eq : size f c = z * (2^k * f.quantum)) :
    k * f.base + q = c := by
  have pos := Rat.mul_pos (two_pow_pos k) (quantum_pos f)
  have l := Rat.floor_le z
  have u := Rat.lt_floor_add_one z
  rw [fl, Rat.intCast_natCast] at l
  rw [fl, Rat.intCast_add, Rat.intCast_natCast] at u
  have lower : size f (k * f.base + q) ≤ size f c := by
    rw [eq, grid_size f k q lo (by omega)]
    exact Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt pos)
  have upper : size f c < size f (k * f.base + q + 1) := by
    rw [eq, Nat.add_assoc, grid_size f k (q+1) (by omega) (by omega), Rat.natCast_add]
    exact Rat.mul_lt_mul_of_pos_right u pos
  have a : ¬ c < k*f.base+q := fun h => Rat.not_le.mpr (size_lt f h) lower
  have b : ¬ k*f.base+q+1 ≤ c := fun h => Rat.not_le.mpr upper (size_le f h)
  omega

private theorem exact_code (x : Rat) (c : Nat) (hc : c < BinaryFormat.double.top)
    (hs : size .double c = absolute x) :
    pack64 (decide (x < 0)) c = nearestDouble x := by
  let f := BinaryFormat.double
  change c < f.top at hc
  have hstep := size_step f c
  have down : ¬ upper f (absolute x) c := by
    change size f c = absolute x at hs
    unfold upper
    grind
  have code : (nearest f x).code = c := by
    apply nearest_codes f (nearest_spec _ _) (s := candidate f x c (Nat.le_of_lt hc))
    apply bracket_nearest f _ c (by rw [hs]; exact Rat.le_refl)
      (by rw [← hs]; exact Rat.le_of_lt hstep) _ (fun _ => rfl)
    simp only [candidate, closer, ite_eq_right down, Nat.min_eq_left (Nat.le_of_lt hc)]
  unfold nearestDouble pack64
  change (nearest .double x).code = c at code
  rw [code]
  rfl

private theorem no_carry (e : Int) (q : Nat)
    (sm : q < 2^52 ↔ e < Format.double.minimumExponent) (hi : q < 2^53) :
    DoubleFields (exponentShift e Format.double.minimumExponent * 2^52 + q)
      (max (e - Format.double.minimumExponent + 1) 0, (q : Int)) := by
  unfold exponentShift
  refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega

-- The last conversion uses toward zero, so its significand stays at the floor.
private theorem round_exact (x : Rat) (input : RoundInput x)
    (c : Nat) (hc : c < BinaryFormat.double.top) (hs : size .double c = absolute x) :
    EveryPath (round (real := Rat) .double x input 0#64 .FPRounding_ZERO true)
      (· = nearestDouble x) := by
  obtain ⟨e,m,q,hp,hq,sm,hi,_⟩ := normalize x input BinaryFormat.double Format.double.minimumExponent rfl
  have nz : x ≠ 0 := input.nonzero
  have pos : 0 < absolute x := by unfold absolute; grind
  have sc := (right_props input _ pos rfl).1
  rw [hp] at sc
  have eq := floor_code .double (exponentShift e Format.double.minimumExponent) q c _
    (by unfold exponentShift; omega) hi hq (hs.trans (scale_split _ _ _ sc .double _ rfl))
  have g := no_carry e q sm hi
  change exponentShift e Format.double.minimumExponent * 2^52 + q = c at eq
  rw [eq] at g
  have safe : ¬ decide (max (e - Format.double.minimumExponent + 1) 0 ≥ (2047 : Int)) = true := by
    have code := g.2.2
    change c < 2047 * 2^52 at hc
    simp only [decide_eq_true_eq] at *
    omega
  have hR := exact_code x c hc hs
  let R := nearestDouble x
  have Y := model_significand e Format.double.minimumExponent m 52 _ double_fractionBits
  have fl : (scaledSignificand e Format.double.minimumExponent m 52).floor = (q : Int) := hq
  unfold round
  rw [everyPath_close]
  unfold roundEarly
  rw [hp]
  simp only [everyEarly_bind, everyEarly_lift, everyEarly_map, everyEarly_pure, everyPath_sample, everyPath_alt, fpcr0_FZ, fpcr0_AH,
    fpcr0_UFE, fpcr0_FZ16, bit01, Bool.and_false, Bool.false_and, Bool.or_false,
    Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
  intros
  have mult_real_eq (a b : Rat) : ArmFull.mult_real a b = Sail.SailReal.mul a b := rfl
  have div_real_eq (a b : Rat) :
      ArmFull.div_real a b = Sail.SailReal.mul a (Sail.SailReal.inv b) := rfl
  have real_power_eq (a : Rat) (n : Int) : ArmFull.real_power a n = Sail.SailReal.zpow a n := rfl
  have sub_real_eq (a b : Rat) :
      ArmFull.sub_real a b = Sail.SailReal.add a (Sail.SailReal.neg b) := rfl
  have to_real_eq (n : Int) : (ArmFull.to_real n : Rat) = Sail.SailReal.ofInt n := rfl
  have round_down_eq (a : Rat) : ArmFull.round_down a = a.floor := rfl
  have lt_real_eq (a b : Rat) : ArmFull.lt_real a b = Sail.SailReal.lt a b := rfl
  have notOdd : (ArmFull.FPRounding.FPRounding_ZERO == ArmFull.FPRounding.FPRounding_ODD) = false := rfl
  have doubleOK : (Format.double.bits != 16 || ArmFull.Functions._get_FPCRType_AHP 0#64 == 0#1) = true := rfl
  -- Simplify division and the sign test before the general product and comparison rules.
  simp only [div_real_eq, lt_real_eq x 0]
  simp only [mult_real_eq, real_power_eq, sub_real_eq, to_real_eq,
    round_down_eq, real_zero, real_bne]
  simp only [real_two, Y, fl, everyEarly_ite,
    everyEarly_bind, everyEarly_lift, everyEarly_map, everyEarly_pure, everyPath_sample,
    everyPath_signal, trapEnabled_zero, true_and, forall_const, ite_true, notOdd,
    Bool.and_false, Bool.false_eq_true, ite_false, doubleOK]
  refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
    refine ⟨fun h => False.elim (safe h), fun h => ⟨fun _ => ?_, fun _ => ?_⟩⟩ <;>
    exact pack_finite x _ _ g _ rfl h rfl _ R hR

private theorem step (m : ToFixed.Rounding) (x : Rat) :
    (if RoundIntegralN.increment m (x - (x.floor : Rat)) x.floor then x.floor + 1 else x.floor)
      = wholeOf m x := by
  have parity (n : Int) : decide (n % 2 = 1) = (n % 2 == 1) := by rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  cases m <;> simp only [RoundIntegralN.increment, wholeOf, lowbit, parity] <;> rfl

private theorem nan_eq (a : BitVec 64) : RoundIntegral.nan (classOf a) = isNaN a := by
  unfold RoundIntegral.nan
  rw [classOf_snan, classOf_qnan]
  unfold isSNaN
  cases isNaN a <;> cases a.getLsbD 51 <;> rfl

private theorem quiet_same (a : BitVec 64) (h : a.getLsbD 51 = true) : a = quiet a := by
  have c : ∀ i, i < 64 → (0x0008000000000000#64).getLsbD i = decide (i = 51) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [quiet, BitVec.getLsbD_or, c i hi]
  by_cases e : i = 51 <;> simp [e, h]

private theorem fields (a : BitVec 64) :
    a.toNat = (sign a).toNat * 2 ^ 63 + expo a * 2 ^ 52 + frac a := by
  have h := a.isLt
  unfold sign expo frac
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  by_cases c : a.toNat / 2 ^ 63 % 2 = 1
  · rw [decide_eq_true c]; simp only [Bool.toNat_true]; omega
  · rw [decide_eq_false c]; simp only [Bool.toNat_false]; omega

private theorem inf_same (a : BitVec 64) (h : isInf a = true) :
    infinity .double (BitVec.ofBool (sign a)) = a := by
  rw [isInf, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  apply BitVec.eq_of_toNat_eq
  rw [fields a, h.1, h.2]
  cases sign a <;> rfl

private theorem zero_same (a : BitVec 64) (h : mag a = 0) :
    zero .double (BitVec.ofBool (sign a)) = a := by
  rw [mag_zero] at h
  apply BitVec.eq_of_toNat_eq
  rw [fields a, h.1, h.2]
  cases sign a <;> rfl

private theorem representable (a : BitVec 64) (f : expo a ≠ 2047) :
    ∃ c < BinaryFormat.double.top, size .double c = absolute (toRat a) := by
  have ht : frac a < 2^52 := (a.extractLsb' 0 52).isLt
  have he : expo a < 2^11 := (a.extractLsb' 52 11).isLt
  refine ⟨expo a * BinaryFormat.double.base + frac a, ?_, ?_⟩
  · change expo a * 2^52 + frac a < 2047 * 2^52
    omega
  have hu : units .double (expo a * BinaryFormat.double.base + frac a) = mag a :=
    units_fields _ _ _ ht
  have hn := size_nonneg .double (expo a * BinaryFormat.double.base + frac a)
  rw [size, hu] at hn ⊢
  unfold absolute toRat val
  cases sign a <;> simp only [ite_true, Bool.false_eq_true, ite_false, Rat.intCast_neg,
    Rat.intCast_natCast, Rat.neg_mul] <;> grind

private theorem repack_path (m : ToFixed.Rounding) (a : BitVec 64)
    (f : expo a ≠ 2047) (nz : mag a ≠ 0) (n : Int) fits
    (eq : n = wholeOf m (toRat a)) :
    EveryPath (RoundIntegral.repack (real := Rat) .double (BitVec.ofBool (sign a)) n fits 0#64)
      (· = doubleToWhole m a) := by
  obtain ⟨c,hc,hs⟩ := representable _ (doubleToWhole_finite m a f)
  rw [toRat_doubleToWhole m a f, ← eq] at hs
  have out : doubleToWhole m a = if n = 0 then pack64 (sign a) 0 else doubleOfInt n := by
    simp [doubleToWhole, isNaN, isInf, isDoubleZero, f, nz, eq]
  rw [out]
  unfold RoundIntegral.repack
  simp only [everyPath_dite, fpcr0_clear]
  refine ⟨fun hz => ?_, fun hn => ?_⟩
  · change decide ((n : Rat) = 0) = true at hz
    have h : (n : Rat) = 0 := of_decide_eq_true hz
    have z : n = 0 := by rw [← Rat.floor_intCast n, h]; rfl
    simp only [ite_eq_left z]
    exact zero_pack _
  · have ne : n ≠ 0 := by
      intro h
      apply hn
      change decide ((n : Rat) = 0) = true
      exact decide_eq_true (by rw [h, Rat.intCast_zero])
    simp only [ite_eq_right ne]
    exact round_exact _ _ c hc hs

private theorem finite_path (m : ToFixed.Rounding) (a : BitVec 64) (exactInexact : Bool)
    (f : expo a ≠ 2047) (nz : mag a ≠ 0) (fits : Nonempty (BoundedRatio 1280 (toRat a))) :
    EveryPath (RoundIntegral.finiteResult .double m exactInexact 0#64
      (BitVec.ofBool (sign a)) (toRat a) fits) (· = doubleToWhole m a) := by
  unfold RoundIntegral.finiteResult
  simp only [everyPath_bump, everyPath_bind]
  refine (repack_path m a f nz _ _ ?_).mono fun r hr => ?_
  · simp only [model_floor, model_ofInt, model_sub, step]
  · split <;> simp only [everyPath_bind, everyPath_signal0, everyPath_pure] <;> exact hr

/-- Every path returns the prescribed bits, whether or not inexact results are reported. -/
theorem doubleToWhole_everyPath (mode : ToFixed.Rounding) (exactInexact : Bool) (a : BitVec 64) :
    EveryPath (RoundIntegral.compute (real := Rat) .double mode exactInexact a 0#64)
      (· = doubleToWhole mode a) := by
  unfold RoundIntegral.compute
  simp only [everyPath_bump, everyPath_bind, everyPath_alt, fpcr0_AH, bit01, Bool.and_false,
    Bool.not_false]
  intro _
  unfold RoundIntegral.computeTail
  rw [everyPath_bind]
  refine everyPath_refine _ _ _ (unpackWithExceptions_everyPath a _ fun v hv checked => ?_)
  unfold RoundIntegral.complete
  simp only [everyPath_bump, everyPath_dite, everyPath_ite, nan_eq, classOf_inf, classOf_zero]
  refine ⟨fun na => ?_, fun na => ⟨fun inf => ?_, fun inf => ⟨fun z => ?_, fun z => ?_⟩⟩⟩
  · unfold processNaN
    simp only [doubleToWhole, ite_eq_left na, classOf_snan, fpcr0_DN, bit01, Bool.false_eq_true, ite_false, ite_true,
      everyPath_ite, everyPath_bind, everyPath_pure, everyPath_signal0, quiet_eq]
    refine ⟨fun _ => True.intro, fun sn => quiet_same a ?_⟩
    simpa [isSNaN, na] using sn
  · rw [doubleToWhole, ite_eq_right na, ite_eq_left inf]
    exact inf_same a inf
  · rw [doubleToWhole, ite_eq_right na, ite_eq_right inf, isDoubleZero, ite_eq_left z]
    exact zero_same a (of_decide_eq_true z)
  · have i := Bool.eq_false_iff.mpr inf
    have fv := finite_value hv na i
    subst v
    exact finite_path mode a exactInexact (finite_expo a na i) (fun h => z (decide_eq_true h)) _

end IsaWitness.Release.Export.FpValue
end
