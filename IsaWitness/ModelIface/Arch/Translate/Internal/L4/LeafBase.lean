/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt
public import IsaWitness.ModelIface.Arch.Translate.Internal.Arith

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

omit hMF in
private def leafBits (c : Cfg) (L : Nat) : Nat :=
  granuleBits c.tgx + stride c.tgx * (3 - L)

private theorem leafBounds (c : Cfg) (L : Nat) (valid : L = 3 ∨ c.blockOK L = true) :
    L ≤ 3 ∧ leafBits c L ≤ 47 := by
  cases hg : c.tgx <;>
    simp [Cfg.blockOK, hg, leafBits, stride, granuleBits] at valid ⊢ <;> omega

private theorem lowFieldBound (d : BitVec 64) (g : Nat) (hg : g ≤ 47) :
    field d.toNat 47 g <<< g < 2 ^ 48 := by
  unfold field
  rw [Nat.shiftLeft_eq]
  calc
    _ < 2 ^ (48 - g) * 2 ^ g :=
      Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos g)
    _ = 2 ^ 48 := by rw [← Nat.pow_add, show 48 - g + g = 48 by omega]

omit hMF in
private def leafLow (d : BitVec 64) (g : Nat) : BitVec 56 :=
  Sail.BitVec.updateSubrange Zeros 47 0
    (Sail.BitVec.castWidth (Sail.BitVec.extractLsb d 47 g +++ Zeros (n := g)))

private theorem leafLowBits (d : BitVec 64) (g : Nat) (hg : g ≤ 47) :
    (leafLow d g).toNat = field d.toNat 47 g <<< g := by
  have width : 47 - g + 1 + g = 48 := by omega
  have zeros (n : Nat) : (Zeros : BitVec n) = 0 := by simp [Zeros]
  simp only [leafLow, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros,
    Nat.sub_zero, BitVec.shiftLeft_zero, BitVec.toNat_or, BitVec.toNat_and,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    castWidth_toNat _ width, BitVec.toNat_append, Sail.BitVec.extractLsb,
    BitVec.extractLsb_toNat]
  have zeroNat (n : Nat) : BitVec.toNat (0 : BitVec n) = 0 := rfl
  simp only [zeroNat, Nat.and_zero, Nat.zero_or, Nat.or_zero]
  have hlt : field d.toNat 47 g <<< g < 2 ^ 56 :=
    Nat.lt_of_lt_of_le (lowFieldBound d g hg) (by decide)
  simpa only [field, show 47 - g + 1 = 47 + 1 - g by omega] using Nat.mod_eq_of_lt hlt

-- CORE: the 48-bit low slice is padded at the leaf size; only the 64 KiB LPA view adds a high
-- nibble.
theorem leafBase_ok : StLeafBase := by
  intro s s0 va c wp0 w hyp d L valid
  have granule : w.tgx = c.tgx := (congrArg Prod.fst hyp.proj).trans hyp.facts.tgx.symm
  obtain ⟨levels, bound⟩ := leafBounds c L valid
  have levelCast : ((3 - L : Nat) : Int) = 3 - (L : Int) := Int.ofNat_sub levels
  have size : TGxGranuleBits c.tgx + (TGxGranuleBits c.tgx - 3) * (FINAL_LEVEL - (L : Int)) =
      (leafBits c L : Int) := by
    cases hg : c.tgx <;> simp [hg, leafBits, stride, TGxGranuleBits, granuleBits, FINAL_LEVEL,
        levelCast]
  have lpa := hyp.facts.lpa
  simp only [runVal, Have52BitPAExt, feature_run, Option.some.injEq] at lpa
  let low := leafLow d (leafBits c L)
  let value := if c.lpa && isG64 c.tgx then
    Sail.BitVec.updateSubrange low 51 48 (Sail.BitVec.extractLsb d 15 12)
    else low
  refine ⟨value, ?_, ?_⟩
  · rw [granule]
    intro t ht
    have feature : featureAt t.regs .FEAT_LPA = c.lpa := by rwa [ht, ← hyp.regs]
    have tg64 : (c.tgx == TGx.TGx_64KB) = isG64 c.tgx := by cases c.tgx <;> rfl
    have bounded : (leafBits c L : Int) ≤ 47 := by exact_mod_cast bound
    have ge : (0 : Int) ≤ (leafBits c L : Int) := Int.natCast_nonneg _
    have len : (47 <b Sail.BitVec.length d) = true := rfl
    have checked : Sail.Int.toNatChecked
        (TGxGranuleBits c.tgx + (TGxGranuleBits c.tgx - 3) * (FINAL_LEVEL - (L : Int))) =
        leafBits c L := by
      rw [size, Sail.Int.toNatChecked_of_nonneg _ ge, Int.toNat_natCast]
    simp [AArch64_LeafBase, Have56BitPAExt, Have52BitPAExt, feature_run, feature,
      tg64, size, bounded, ge, len, value, ArmFull.assert, PreSail.assert,
      bind, EStateM.bind, pure, EStateM.pure]
    split
    · exact congrArg (fun g => (EStateM.Result.ok
        (Sail.BitVec.updateSubrange (leafLow d g) 51 48 (Sail.BitVec.extractLsb d 15 12)) t :
        EStateM.Result _ _ _)) checked
    · exact congrArg (fun g => (EStateM.Result.ok (leafLow d g) t : EStateM.Result _ _ _)) checked
  · have lowEq := leafLowBits d (leafBits c L) bound
    change low.toNat = _ at lowEq
    by_cases high : (c.lpa && isG64 c.tgx) = true
    · simp only [value, high, ite_true, Cfg.leafBase]
      rw [upd_hi_toNat _ _ ?_]
      · rw [lowEq]; rfl
      · rw [lowEq]; exact lowFieldBound d _ bound
    · simp only [value, high, Cfg.leafBase]
      exact lowEq


end IsaWitness.Std.Translate.Proof
