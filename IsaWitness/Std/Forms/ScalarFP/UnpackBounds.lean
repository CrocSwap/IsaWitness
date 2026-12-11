/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.ScalarFP.FiniteOperands
public import IsaWitness.Std.Forms.ScalarFP.ResultRefinement
public import IsaWitness.Std.Forms.ScalarFP.UnpackBounds.Defs
import all IsaWitness.Std.Forms.ScalarFP.UnpackBounds.Defs

@[expose] public section

/-! Successful scalar FP unpacking returns a bounded ratio whenever the operand is finite. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions FPType
set_option autoImplicit false
set_option maxRecDepth 4096

namespace IsaWitness.Std.Forms.ScalarFP

namespace Effects

theorem ensures_pure {α : Type} {v : α} {property : α → Prop} (h : property v) :
    Returns (pure v) property := h

theorem ensures_seq {α β : Type} {m : Effects α} {k : α → Effects β} {property : β → Prop}
    (h : ∀ x, (k x).Returns property) : (m >>= k).Returns property :=
  returns_bind (returns_all m) (fun x _ => h x)

theorem ensures_if {α : Type} (condition : Prop) [Decidable condition]
    {yes no : Effects α} {property : α → Prop}
    (hy : condition → yes.Returns property) (hn : ¬condition → no.Returns property) :
    (if condition then yes else no).Returns property := by
  by_cases h : condition
  · simpa only [ite_eq_left h] using hy h
  · simpa only [ite_eq_right h] using hn h

theorem Returns.sound {α : Type} {m : Effects α} {property : α → Prop}
    (h : m.Returns property) : m.Ensures property := by
  intro s t v ran
  have eq := congrArg (fun (p : Effects α) => p.sail s)
    (refineResult_bind m h (fun a => pure a))
  change (Effects.sail (refineResult m h >>= fun a => pure a.val)) s =
    (Effects.sail (m >>= fun a => pure a)) s at eq
  rw [sail_bind_effect, sail_bind_effect] at eq
  change EStateM.bind (refineResult m h).sail (fun a => (pure a.val : Effects α).sail) s =
    EStateM.bind m.sail (fun a => (pure a : Effects α).sail) s at eq
  simp only [EStateM.bind, ran, Effects.sail, EStateM.pure] at eq
  cases hget : (refineResult m h).sail s with
  | error e state => simp only [hget, reduceCtorEq] at eq
  | ok a state =>
    rw [hget] at eq
    have same := (EStateM.Result.ok.inj eq).1
    exact same ▸ a.property

end Effects

variable {R : Type} [SailReal R] [SailReal.Laws R]

private theorem finiteZero : checkedOperand (FPType_Zero, (0 : R)) :=
  ⟨fun _ => ⟨BoundedRatio.integer 0 1280 (by exact Nat.pow_pos (by decide))⟩,
    fun _ impossible => False.elim (impossible rfl)⟩

omit [SailReal.Laws R] in
private theorem finiteOther {x : R} {kind : FPType} (h : ¬ finiteType kind) :
    checkedOperand (kind, x) :=
  ⟨fun hk => False.elim (h hk), fun hk _ => False.elim (h hk)⟩

private theorem finiteSign (sign : BitVec 1) {operand : FPType × R} (h : checkedOperand operand) :
    checkedOperand (operand.1, if sign == 1#1 then neg_real operand.2 else operand.2) := by
  constructor
  · intro finite
    obtain ⟨bound⟩ := h.1 finite
    split
    · exact ⟨bound.negate⟩
    · exact ⟨bound⟩
  · intro finite kind
    split
    · exact IsaWitness.Std.RealLaws.neg_ne_zero (h.2 finite kind)
    · exact h.2 finite kind

private theorem bounds16 (fpval : BitVec 16) (fpcr : BitVec 64) :
    let exponent : BitVec 5 := Sail.BitVec.extractLsb fpval 14 10
    let fraction : BitVec 10 := Sail.BitVec.extractLsb fpval 9 0
    checkedOperand (if IsZero exponent then
      if IsZero fraction || ((_get_FPCRType_FZ16 fpcr) == 1#1) then (FPType_Zero, (0 : R))
      else (FPType_Denormal,
        mult_real (real_power (2 : R) (-14))
          (mult_real (to_real fraction.toNat) (real_power (2 : R) (-10))))
    else if IsOnes exponent && ((_get_FPCRType_AHP fpcr) == 0#1) then
      if IsZero fraction then (FPType_Infinity, real_power (2 : R) 1000000)
      else
        (if (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access fraction 9])) == 1#1
         then FPType_QNaN else FPType_SNaN, 0)
    else (FPType_Nonzero,
      mult_real (real_power (2 : R) ((exponent.toNat : Int) - 15))
        (add_real (1 : R) (mult_real (to_real fraction.toNat) (real_power (2 : R) (-10)))))) := by
  dsimp only
  repeat' split
  · exact finiteZero
  · rename_i flush
    refine ⟨fun _ => ⟨finiteDenormal _ (by decide) (-14) (by decide)⟩, fun _ _ => ?_⟩
    apply finiteDenormal_nonzero
    intro zero
    apply flush
    simp only [zero, Bool.true_or]
  · exact finiteOther (by simp [finiteType])
  · exact finiteOther (by simp [finiteType])
  · exact finiteOther (by simp [finiteType])
  · exact ⟨fun _ => ⟨finiteHalf _ _⟩, fun _ _ => finiteNormal_nonzero _ _⟩

private theorem pairEta {a b : Type} (p : a × b) : (p.1, p.2) = p := by
  cases p
  rfl

private theorem boundsWide (expZero expOnes fracZero flush fz fpexc quiet : Bool)
    (fpcr : BitVec 64) (normal denormal infinityValue : R)
    (normalBound : BoundedRatio 1280 normal) (denormalBound : BoundedRatio 1280 denormal)
    (normalNonzero : normal ≠ (Sail.SailReal.zero : R))
    (denormalNonzero : fracZero ≠ true → denormal ≠ (Sail.SailReal.zero : R)) :
    (if expZero then
       if fracZero then pure (FPType_Zero, (0 : R))
       else if flush then
         if fz then do
           (if fpexc then Effects.signal .FPExc_InputDenorm fpcr else pure ())
           pure (FPType_Zero, (0 : R))
         else pure (FPType_Zero, (0 : R))
       else pure (FPType_Denormal, denormal)
     else pure (if expOnes then
       if fracZero then (FPType_Infinity, infinityValue)
       else (if quiet then FPType_QNaN else FPType_SNaN, (0 : R))
     else (FPType_Nonzero, normal)) : Effects (FPType × R)).Returns checkedOperand := by
  refine Effects.ensures_if (expZero = true) (property := checkedOperand) ?_ ?_ <;> intro
  · refine Effects.ensures_if (fracZero = true) (property := checkedOperand) ?_ ?_
    · intro
      exact Effects.ensures_pure finiteZero
    · intro fracNotZero
      refine Effects.ensures_if (flush = true) (property := checkedOperand) ?_ ?_ <;> intro
      · refine Effects.ensures_if (fz = true) (property := checkedOperand) ?_ ?_ <;> intro
        · cases fpexc
          · exact Effects.ensures_pure finiteZero
          · exact Effects.ensures_seq (fun _ => Effects.ensures_pure finiteZero)
        · exact Effects.ensures_pure finiteZero
      · exact Effects.ensures_pure ⟨fun _ => ⟨denormalBound⟩, fun _ _ => denormalNonzero fracNotZero⟩
  · apply Effects.ensures_pure
    repeat' split
    · exact finiteOther (by simp [finiteType])
    · exact finiteOther (by simp [finiteType])
    · exact finiteOther (by simp [finiteType])
    · exact ⟨fun _ => ⟨normalBound⟩, fun _ _ => normalNonzero⟩

-- CORE: the captured finite operand value remains a bounded rational through sign application.
theorem unpackBits_returns (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    ((unpackBits (real := R) fmt fpval fpcr fpexc false)).Returns
      (fun p => checkedOperand (p.1, p.2.2)) := by
  unfold unpackBits
  iterate 4 (apply Effects.ensures_seq; intro)
  apply Effects.ensures_seq
  intro alt
  iterate 3 (apply Effects.ensures_seq; intro)
  refine Effects.returns_bind (p := fun p => checkedOperand (p.1, p.2.2)) ?_ ?_
  · cases fmt
    · simp (config := {decide := true}) only [Format.bits, Sail.BitVec.length, BitVec.reduceBEq,
        Bool.not_false, Bool.true_and, Bool.true_eq, ↓reduceIte]
      apply Effects.ensures_pure
      apply bounds16
    all_goals
      simp (config := {decide := true}) only [Format.bits, Sail.BitVec.length, BitVec.reduceBEq,
        Bool.not_false, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
        Bool.true_eq, Bool.false_eq_true, ↓reduceIte]
    · iterate 2 (apply Effects.ensures_seq; intro)
      refine Effects.returns_bind (p := checkedOperand) ?_ ?_
      · let e : BitVec 8 := Sail.BitVec.extractLsb fpval 30 23
        let f : BitVec 23 := Sail.BitVec.extractLsb fpval 22 0
        let fz := (_get_FPCRType_FZ fpcr == 1#1) && !(alt && _get_FPCRType_AH fpcr == 1#1)
        let flush := fz || (alt && _get_FPCRType_FIZ fpcr == 1#1)
        let quiet := (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access f 22])) == 1#1
        simp only [pairEta, Bool.false_eq_true, ↓reduceIte]
        exact boundsWide (IsZero e) (IsOnes e) (IsZero f) flush fz fpexc quiet fpcr _ _
          (real_power (2 : R) 1000000) (finiteSingle e f) (finiteDenormal f (by decide) (-126) (by decide))
          (finiteNormal_nonzero f _) (finiteDenormal_nonzero f (-126))
      · rintro ⟨kind, value⟩ h
        exact Effects.ensures_pure h
    · refine Effects.returns_bind (p := checkedOperand) ?_ ?_
      · let e : BitVec 11 := Sail.BitVec.extractLsb fpval 62 52
        let f : BitVec 52 := Sail.BitVec.extractLsb fpval 51 0
        let fz := (_get_FPCRType_FZ fpcr == 1#1) && !(alt && _get_FPCRType_AH fpcr == 1#1)
        let flush := fz || (alt && _get_FPCRType_FIZ fpcr == 1#1)
        let quiet := (BitVec.setWidth 1 (BitVec.join1 [Sail.BitVec.access f 51])) == 1#1
        simp only [pairEta, Bool.false_eq_true, ↓reduceIte]
        exact boundsWide (IsZero e) (IsOnes e) (IsZero f) flush fz fpexc quiet fpcr _ _
          (real_power (2 : R) 1000000) (finiteDouble e f) (finiteDenormal f (by decide) (-1022) (by decide))
          (finiteNormal_nonzero f _) (finiteDenormal_nonzero f (-1022))
      · rintro ⟨kind, value⟩ h
        exact Effects.ensures_pure h
  · rintro ⟨kind, sign, value⟩ h
    exact Effects.ensures_pure (finiteSign sign h)

theorem unpackBase_returns (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    (unpackBase (real := R) fmt fpval fpcr fpexc).Returns
      (fun p => checkedOperand (p.1, p.2.2)) := by
  unfold unpackBase
  iterate 3 (apply Effects.ensures_seq; intro)
  refine Effects.returns_bind (unpackBits_returns fmt fpval fpcr fpexc) ?_
  rintro ⟨kind, sign, value⟩ h
  exact Effects.ensures_pure h

theorem unpackWithExceptions_returns (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    (unpackWithExceptions (real := R) fmt fpval fpcr fpexc).Returns
      (fun p => checkedOperand (p.1, p.2.2)) := by
  unfold unpackWithExceptions
  iterate 3 (apply Effects.ensures_seq; intro)
  refine Effects.returns_bind (unpackBase_returns fmt fpval _ fpexc) ?_
  rintro ⟨kind, sign, value⟩ h
  exact Effects.ensures_pure h

theorem unpack_returns (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64) :
    (unpack (real := R) fmt fpval fpcr).Returns
      (fun p => checkedOperand (p.1, p.2.2)) := by
  unfold unpack
  iterate 3 (apply Effects.ensures_seq; intro)
  refine Effects.returns_bind (unpackBase_returns fmt fpval _ true) ?_
  rintro ⟨kind, sign, value⟩ h
  exact Effects.ensures_pure h

theorem unpackBits_bounded (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    (unpackBits (real := R) fmt fpval fpcr fpexc false).Ensures
      (fun p => withinFinite (p.1, p.2.2)) :=
  fun s t v ran => ((unpackBits_returns fmt fpval fpcr fpexc).sound s t v ran).1

theorem unpackBase_bounded (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    (unpackBase (real := R) fmt fpval fpcr fpexc).Ensures
      (fun p => withinFinite (p.1, p.2.2)) :=
  fun s t v ran => ((unpackBase_returns fmt fpval fpcr fpexc).sound s t v ran).1

theorem unpack_bounded (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64) :
    (unpack (real := R) fmt fpval fpcr).Ensures
      (fun p => withinFinite (p.1, p.2.2)) :=
  fun s t v ran => ((unpack_returns fmt fpval fpcr).sound s t v ran).1

theorem unpackWithExceptions_bounded (fmt : Format) (fpval : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) :
    (unpackWithExceptions (real := R) fmt fpval fpcr fpexc).Ensures
      (fun p => withinFinite (p.1, p.2.2)) :=
  fun s t v ran => ((unpackWithExceptions_returns fmt fpval fpcr fpexc).sound s t v ran).1


end IsaWitness.Std.Forms.ScalarFP
