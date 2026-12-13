module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Run

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

theorem upd_zero_toNat (d : BitVec 64) (g : Nat) (hg : g ≤ 47) :
    (Sail.BitVec.updateSubrange (0#56) 47 g (Sail.BitVec.extractLsb d 47 g)).toNat = field d.toNat
        47 g <<< g := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb, field,
    BitVec.and_zero, BitVec.zero_or, BitVec.testBit_toNat, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight,
    BitVec.zeroExtend_eq_setWidth]
  by_cases h1 : g ≤ i
  · by_cases h2 : i ≤ 47
    · simp [h1, show i < 56 by omega, show ¬ i < g by omega, show i - g < 56 by omega,
        show i - g < 47 - g + 1 by omega, show i - g < 48 - g by omega]
    · simp [h1, show ¬ i - g < 47 - g + 1 by omega, show ¬ i - g < 48 - g by omega]
  · simp [h1]

theorem upd_hi_toNat (x : BitVec 56) (d : BitVec 64) (hx : x.toNat < 2 ^ 48) :
    (Sail.BitVec.updateSubrange x 51 48 (Sail.BitVec.extractLsb d 15 12)).toNat =
      x.toNat ||| field d.toNat 15 12 <<< 48 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hxi : 48 ≤ i → x.getLsbD i = false := fun h => by
    rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right
      (by omega) h))
  simp only [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb, field,
    BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_extractLsb, Nat.testBit_or,
        Nat.testBit_shiftLeft,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, BitVec.zeroExtend_eq_setWidth]
  by_cases h1 : 48 ≤ i
  · by_cases h2 : i ≤ 51
    · rw [hxi h1]
      simp [h1, show i < 56 by omega, show ¬ i < 48 by omega, show i - 48 < 56 by omega,
        show i - 48 < 4 by omega, show 12 + (i - 48) = i - 48 + 12 by omega]
    · rw [hxi h1]
      simp [h1, show ¬ i - 48 < 4 by omega, show ¬ i - 48 < 51 - 48 + 1 by omega]
  · by_cases h3 : i < 56
    · simp [h3, h1, show i < 48 by omega]
    · simp [h3, h1, BitVec.getLsbD_of_ge x i (by omega)]

/-- NextTableBase for a 64-bit descriptor without DS: the spec's next-table address. -/
theorem nextTableBase_runs (c : Cfg) (d : BitVec 64) (s0 s : State) (hs : s.regs = s0.regs) (v56 :
    Bool)
    (h56 : RegsVal (Have56BitPAExt ()) s0 v56) (h52 : RegsVal (Have52BitPAExt ()) s0 c.lpa)
    {P : BitVec 56 → State → Prop}
    (hP : ∀ v : BitVec 56, v.toNat = c.nextTable d.toNat → P v s) :
    Runs (AArch64_NextTableBase d 0#1 0#1 c.tgx) s P := by
  have e01 : ((0#1 : BitVec 1) == 1#1) = false := rfl
  unfold AArch64_NextTableBase
  refine Runs.bind ?_
  cases htg : c.tgx
  all_goals refine Runs.bind (Runs.assert rfl (Runs.pure ?_))
  all_goals refine Runs.bind (Runs.bind (Runs.regsVal h56 hs (Runs.pure ?_)))
  all_goals simp only [e01, Bool.and_false, Bool.false_eq_true, ite_false]
  all_goals refine Runs.bind (Runs.bind (Runs.regsVal h52 hs (Runs.pure ?_)))
  · simp only [show (TGx.TGx_4KB == TGx.TGx_64KB) = false from rfl, Bool.and_false,
      Bool.false_eq_true, ite_false]
    refine Runs.pure (hP _ ?_)
    simp only [Cfg.nextTable, htg, granuleBits, isG64, Bool.and_false, Bool.false_eq_true,
        ite_false]
    exact upd_zero_toNat d 12 (by omega)
  · simp only [show (TGx.TGx_16KB == TGx.TGx_64KB) = false from rfl, Bool.and_false,
      Bool.false_eq_true, ite_false]
    refine Runs.pure (hP _ ?_)
    simp only [Cfg.nextTable, htg, granuleBits, isG64, Bool.and_false, Bool.false_eq_true,
        ite_false]
    exact upd_zero_toNat d 14 (by omega)
  · simp only [show (TGx.TGx_64KB == TGx.TGx_64KB) = true from rfl, Bool.and_true]
    have hz : (Sail.BitVec.updateSubrange (Zeros : BitVec 56) 47 16 (Sail.BitVec.extractLsb d 47
        16)).toNat =
        field d.toNat 47 16 <<< 16 := upd_zero_toNat d 16 (by omega)
    cases hl : c.lpa
    · simp only [Bool.false_eq_true, ite_false]
      refine Runs.pure (hP _ ?_)
      simp only [Cfg.nextTable, htg, granuleBits, isG64, hl, Bool.false_and, Bool.false_eq_true,
          ite_false]
      exact hz
    · simp only [ite_true]
      refine Runs.bind (Runs.assert rfl (Runs.pure (hP _ ?_)))
      simp only [Cfg.nextTable, htg, granuleBits, isG64, hl, Bool.and_self, ite_true]
      rw [upd_hi_toNat _ _ ?_]
      · rw [hz]
      · rw [hz]; simp only [field, Nat.shiftLeft_eq]
        have := Nat.mod_lt (d.toNat >>> 16) (Nat.two_pow_pos (47 + 1 - 16))
        simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reducePow] at this ⊢
        omega

theorem or_index_toNat (b : BitVec 56) (va : BitVec 64) (msb lsb : Nat) (h1 : lsb ≤ msb)
    (h3 : msb - lsb + 1 + 3 ≤ 56) :
    (b ||| Sail.BitVec.zeroExtend (Sail.BitVec.extractLsb va msb lsb ++ (0#3)) 56).toNat =
      b.toNat ||| field va.toNat msb lsb <<< 3 := by
  rw [BitVec.toNat_or]
  congr 1
  simp only [Sail.BitVec.zeroExtend, Sail.BitVec.extractLsb, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth,
    BitVec.toNat_append, BitVec.extractLsb_toNat, BitVec.toNat_ofNat, Nat.zero_mod, Nat.or_zero,
        field,
    Nat.shiftRight_eq_div_pow]
  rw [show msb + 1 - lsb = msb - lsb + 1 by omega]
  apply Nat.mod_eq_of_lt
  have := Nat.mod_lt (va.toNat / 2 ^ lsb) (Nat.two_pow_pos (msb - lsb + 1))
  rw [Nat.shiftLeft_eq]
  calc va.toNat / 2 ^ lsb % 2 ^ (msb - lsb + 1) * 2 ^ 3 < 2 ^ (msb - lsb + 1) * 2 ^ 3 :=
        Nat.mul_lt_mul_of_pos_right this (by decide)
    _ = 2 ^ (msb - lsb + 1 + 3) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) h3
end IsaWitness.Std.Translate.Proof