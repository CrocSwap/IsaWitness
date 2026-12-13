/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.UserView.ExclusiveEffectsAuto
public import IsaWitness.ModelIface.Step.Kit.UserView.Liftable
import IsaWitness.ModelIface.Step.Kit.UserView.Liftable
public import Sail.AbstractRealRat
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.ExclPairLoad
open IsaWitness.Std.UserView.ExclusiveEffectsAuto
set_option autoImplicit false

namespace IsaWitness.Std.UserView
open IsaWitness.Std.Forms.LoadStore.Exclusive

/-- The overlap route reaches the unknown-destination execution branch exactly
when the destination registers overlap and the constrained choice has rank two. -/
theorem ldxpOverlap_unknown_iff (rt rt2 : BitVec 5) (rank : Int) (lower : 0 ≤ rank)
    (upper : rank ≤ 2) :
    (if rt.toNat == rt2.toNat then pairAction rank else .transfer false) = .transfer true ↔
      rt = rt2 ∧ rank = 2 := by
  have possible : rank = 0 ∨ rank = 1 ∨ rank = 2 := by omega
  rcases possible with rfl | rfl | rfl <;>
    by_cases equal : rt = rt2 <;>
    simp [equal, pairAction, BitVec.toNat_inj]

/-- The selected execution body cannot invoke the named defect on a 32-bit
element pair, or when decode selected a known destination. -/
theorem ldxpOverlap128_excluded (acqrel : Bool) (elsz : Nat) (unknown : Bool)
    (rn rt rt2 : BitVec 5) (scope : elsz = 32 ∨ unknown = false) :
    (exclLoadPairProg acqrel elsz unknown rn rt rt2).Calls
      [.branchTargetException, .spAlignmentFault, .setExclusive, .profile, .read,
       .alignmentAbort] :=
        by
  rcases scope with rfl | rfl
  · cases unknown <;> repeat' (first | exclusive_effect_step | effect_step)
  · by_cases h : elsz = 32
    · subst elsz
      repeat' (first | exclusive_effect_step | effect_step)
    · unfold exclLoadPairProg
      simp only [Bool.false_eq_true, ↓reduceIte, h]
      repeat' (first | exclusive_effect_step | effect_step)


/-- Outside a 128-bit LDXP with equal destination registers and an UNKNOWN
overlap choice, a transfer continuation cannot call the named model defect. -/
theorem ldxpOverlap128_scopedExclusion (x : LDXP.Fields) (rank : Int)
    (lower : 0 ≤ rank) (upper : rank ≤ 2)
    (outside : x.sz = 0#1 ∨ x.Rt ≠ x.Rt2 ∨ rank ≠ 2) (unknown : Bool)
    (selected : (if x.Rt.toNat == x.Rt2.toNat then pairAction rank else .transfer false) =
     .transfer unknown) :
    (exclLoadPairProg false (LDXP.elsz x) unknown x.Rn x.Rt x.Rt2).Calls
      [.branchTargetException, .spAlignmentFault, .setExclusive, .profile, .read,
       .alignmentAbort] :=
        by
  apply ldxpOverlap128_excluded
  rcases outside with small | distinct | known
  · exact .inl (by simp [LDXP.elsz, small])
  · right
    cases unknown
    · rfl
    · exact False.elim (distinct ((ldxpOverlap_unknown_iff _ _ _ lower upper).mp selected).1)
  · right
    cases unknown
    · rfl
    · exact False.elim (known ((ldxpOverlap_unknown_iff _ _ _ lower upper).mp selected).2)

/-- Outside a 128-bit LDAXP with equal destination registers and an UNKNOWN
overlap choice, a transfer continuation cannot call the named model defect. -/
theorem ldaxpOverlap128_scopedExclusion (x : LDAXP.Fields) (rank : Int)
    (lower : 0 ≤ rank) (upper : rank ≤ 2)
    (outside : x.sz = 0#1 ∨ x.Rt ≠ x.Rt2 ∨ rank ≠ 2) (unknown : Bool)
    (selected : (if x.Rt.toNat == x.Rt2.toNat then pairAction rank else .transfer false) =
     .transfer unknown) :
    (exclLoadPairProg true (LDAXP.elsz x) unknown x.Rn x.Rt x.Rt2).Calls
      [.branchTargetException, .spAlignmentFault, .setExclusive, .profile, .read,
       .alignmentAbort] :=
        by
  apply ldxpOverlap128_excluded
  rcases outside with small | distinct | known
  · exact .inl (by simp [LDAXP.elsz, small])
  · right
    cases unknown
    · rfl
    · exact False.elim (distinct ((ldxpOverlap_unknown_iff _ _ _ lower upper).mp selected).1)
  · right
    cases unknown
    · rfl
    · exact False.elim (known ((ldxpOverlap_unknown_iff _ _ _ lower upper).mp selected).2)

/-- At exact-rational specialization, the positive normal FSQRT operand 2.0
reaches the internal real error before rounding. The decoder replay in ModelFindingReplay checks the
    full instruction on the same operand. -/
theorem fsqrt_two_realInexact (s : State) :
    sqrt_real (2 : Rat) s = .error (.RealInexact "sqrt_real") s := by
  rw [sqrt_real, SailReal.rat_sqrt?]
  have noSquare : ratSqrt? (2 : Rat) = none := by decide +kernel
  rw [noSquare]
  rfl

/-- The ACCDATA_EL1 payload source of ST64BV0 is outside the v1 read class. -/
theorem st64bv0_accdataOutsideReadClass :
    Loc.bBitVec_64 .ACCDATA_EL1 ∈ readsOutside v1Profile Forms.LoadStore.St64bv0.spec := by
  decide +kernel

theorem st64bv0_notLiftable :
    liftable v1Profile Forms.LoadStore.St64bv0.spec Forms.LoadStore.St64bv0.effects = false := by
  decide +kernel

end IsaWitness.Std.UserView
end
