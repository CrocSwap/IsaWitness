/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

private theorem pas_det (ps : BitVec 3) (tgx : TGx) (s : State) :
    DetH (AArch64_PhysicalAddressSize 0#1 ps tgx) (AArch64_PhysicalAddressSize 0#1 ps tgx) s Eq :=
        by
  unfold AArch64_PhysicalAddressSize
  det_tac

-- CORE: the high-bit slice mask is the exact predicate for a nonzero shifted address.
private theorem sliceMask56 (n : Nat) (positive : 0 < n) (inside : n < 56) :
    slice_mask (n := 56) (n : Int) (55 - (n : Int) + 1) =
      (BitVec.ofNat 56 (2 ^ (56 - n) - 1) <<< n) := by
  have diff : (55 : Int) - (n : Int) + 1 = ((56 - n : Nat) : Int) := by omega
  unfold slice_mask
  simp only [diff]
  split
  · rename_i h
    have impossible := of_decide_eq_true h
    omega
  simp only [Sail.BitVec.castWidth_eq]
  change ((1#56 <<< (56 - n)) - 1#56) <<< n = _
  congr 1
  have powBound : 2 ^ (56 - n) < 2 ^ 56 :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have shifted : (1#56 <<< (56 - n)).toNat = 2 ^ (56 - n) := by
    rw [BitVec.toNat_shiftLeft, show (1#56).toNat = 1 from rfl,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt powBound]
  have enough : 1#56 ≤ 1#56 <<< (56 - n) := by
    change 1 ≤ (1#56 <<< (56 - n)).toNat
    rw [shifted]
    exact Nat.one_le_two_pow
  apply BitVec.eq_of_toNat_eq
  have resultNat : (BitVec.ofNat 56 (2 ^ (56 - n) - 1)).toNat = 2 ^ (56 - n) - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le enough, shifted, show (1#56).toNat = 1 from rfl, resultNat]

private theorem maskedHighNat (a : BitVec 56) (n : Nat) (inside : n < 56) :
    (a &&& (BitVec.ofNat 56 (2 ^ (56 - n) - 1) <<< n)).toNat =
      (a.toNat >>> n) <<< n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [BitVec.toNat_and, Nat.testBit_and, BitVec.testBit_toNat, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, ge_iff_le]
  by_cases low : i < n
  · simp [low, show ¬ n ≤ i by omega]
  · by_cases bounded : i < 56
    · simp [low, bounded, show n ≤ i by omega, show i - n < 56 by omega,
        show i - n < 56 - n by omega, show n + (i - n) = i by omega]
    · simp [bounded, low, show n + (i - n) = i by omega,
        BitVec.getLsbD_of_ge a i (by omega)]

private theorem subrange_zero (a : BitVec 56) (n : Nat) (positive : 0 < n) (inside : n < 56) :
    is_zero_subrange a 55 (n : Int) = (a.toNat >>> n == 0) := by
  apply Bool.eq_iff_iff.mpr
  change (a &&& slice_mask (n := 56) (n : Int) (55 - (n : Int) + 1) == 0#56) = true ↔ _
  rw [sliceMask56 n positive inside]
  have nonzero : 2 ^ n ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos n)
  simp only [beq_iff_eq, BitVec.toNat_eq, BitVec.toNat_ofNat, Nat.zero_mod, maskedHighNat a n
      inside,
    Nat.shiftLeft_eq, Nat.mul_eq_zero, nonzero, or_false]

theorem oor_ok : StOOR := by
  intro s s0 va c wp0 w h a
  have zero := h.facts.zero
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
  have d128 : wp0.d128 = 0#1 := zero.1
  have fields := h.proj
  simp only [wpProj, Prod.mk.injEq] at fields
  obtain ⟨tg, _, _, _, _, _, _, _, _, _, _, ps, _⟩ := fields
  obtain ⟨o, observed, oa⟩ := h.facts.oa
  rw [d128] at observed
  have atLeast := (pas_okAll 0#1 wp0.ps wp0.tgx).runVal observed
  intro t ht
  obtain ⟨v, u, hr, frame, hv⟩ := (pas_det wp0.ps wp0.tgx s0).runVal (p := id) observed h.regs t ht
  change v = o at hv
  subst v
  refine ⟨c.oaOutOfRange a.toNat, u, ?_, frame, rfl⟩
  simp only [AArch64_OAOutOfRange, tg, ps, bind, EStateM.bind, hr, pure, EStateM.pure,
      Cfg.oaOutOfRange, oa]
  by_cases small : o < 56
  · have natSmall : o.toNat < 56 := by omega
    have natPos : 0 < o.toNat := by omega
    have cast : (o.toNat : Int) = o := by omega
    rw [← cast, subrange_zero a o.toNat natPos natSmall]
    simp [small, natSmall, cast, bne]
  · have natLarge : ¬ o.toNat < 56 := by omega
    simp [small, natLarge]


end IsaWitness.Std.Translate.Proof
