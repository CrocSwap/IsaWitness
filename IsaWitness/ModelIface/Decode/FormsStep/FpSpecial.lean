/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpUnpack

/-!
# Scalar FP result refinement, NaN, and denormal handling (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open FPExc FPType
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpSpecial

abbrev IsNaN (kind : FPType) : Prop := kind = .FPType_SNaN ∨ kind = .FPType_QNaN

def processNaN (fmt : Format) (op : BitVec fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) (kind : FPType) (_valid : IsNaN kind) : Effects (BitVec fmt.bits) := do
  let result ← if kind == .FPType_SNaN then do
    if fpexc then Effects.signal .FPExc_InvalidOp fpcr
    pure (BitVec.update op (fractionBits fmt - 1).toNat (Bit 1#1))
  else pure op
  if _get_FPCRType_DN fpcr == 1#1 then defaultNaN fmt fpcr else pure result

def processDenorms (fmt : Format) (type1 type2 : FPType) (fpcr : BitVec 64) : Effects Unit := do
  let altfp ← (pure ((← Effects.alternateFP) && (_get_FPCRType_AH fpcr == 1#1)) : Effects Bool)
  if (altfp && ((fmt.bits : Int) != 16)) &&
      ((BEq.beq type1 FPType_Denormal) || (BEq.beq type2 FPType_Denormal)) then
    Effects.signal FPExc_InputDenorm fpcr
  else pure ()

def processDenorms3 (fmt : Format) (type1 type2 type3 : FPType) (fpcr : BitVec 64) :
    Effects Unit := do
  let altfp ← pure ((← Effects.alternateFP) && (_get_FPCRType_AH fpcr == 1#1))
  if (altfp && ((fmt.bits : Int) != 16)) &&
      (((BEq.beq type1 FPType_Denormal) || (BEq.beq type2 FPType_Denormal)) ||
       (BEq.beq type3 FPType_Denormal)) then
    Effects.signal FPExc_InputDenorm fpcr
  else pure ()

private theorem modelGen_run_FPType (l : ChoiceLabel) :
    ModelGen.run .«FPType» l = undefined_FPType l () := rfl

private theorem modelGen_ty_FPType : ModelGen.ty .«FPType» = FPType := rfl

theorem kind_eq {kind expected : FPType} (h : (kind == expected) = true) :
    kind = expected := by
  cases kind <;> cases expected <;> first | rfl | cases h


private theorem pure_sail {α : Type} (x : α) :
    (pure x : Effects α).sail = (pure x : SailM α) := rfl

theorem processNaN_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (op : BitVec
      fmt.bits) (fpcr : BitVec 64)
    (fpexc : Bool) (kind : FPType) (valid : IsNaN kind) :
    (processNaN fmt op fpcr fpexc kind valid).sail = FPProcessNaN__1 kind op fpcr fpexc := by
  rcases valid with h | h <;> subst kind <;> cases fmt <;>
    cases fpexc <;> cases dn : _get_FPCRType_DN fpcr == 1#1 <;>
    simp (config := {decide := true}) only [processNaN, FPProcessNaN__1,
      Format.bits, fractionBits, exponentBits, Sail.BitVec.length, ArmFull.assert, PreSail.assert,
      Effects.sail_bind_effect, pure_sail, Effects.sail_if, Effects.sail_signal,
      defaultNaN_sail, dn, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      pure_bind, bind_assoc, bind_pure, map_eq_pure_bind, Sail.BitVec.castWidth_eq] <;> rfl

def processNaNs (fmt : Format) (type1 type2 : FPType)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    Effects (Bool × BitVec fmt.bits) := do
  let done ← (( do (Effects.sample 919 Undef.bool trivial) ) : Effects Bool )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (Effects.sample 920 (Undef.bits fmt.bits) trivial)) ) : Effects
      (BitVec fmt.bits) )
  let altfp ← (( do
    (pure ((← do
          Effects.alternateFP) && (((_get_FPCRType_AH fpcr) == 1#1) : Bool))) ) : Effects Bool )
  let op1_nan : Bool := ((BEq.beq type1 FPType_SNaN) || (BEq.beq type1 FPType_QNaN))
  let op2_nan : Bool := ((BEq.beq type2 FPType_SNaN) || (BEq.beq type2 FPType_QNaN))
  let any_snan : Bool := ((BEq.beq type1 FPType_SNaN) || (BEq.beq type2 FPType_SNaN))
  let type_nan : FPType :=
    if (any_snan : Bool)
    then FPType_SNaN
    else FPType_QNaN
  have type_nan_valid : IsNaN type_nan := by
    dsimp [type_nan]
    split <;> simp only [IsNaN, true_or, or_true]
  if (((altfp && op1_nan) && op2_nan) : Bool)
  then
    (do
      let done : Bool := true
      let w__3 ← (( do (processNaN fmt op1 fpcr fpexc type_nan (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
      let result := (w__3 : (BitVec fmt.bits))
      (pure ((done, result))))
  else
    (do
      if h : (type1 == FPType_SNaN) = true
      then
        (do
          let done : Bool := true
          let w__4 ← (( do (processNaN fmt op1 fpcr fpexc type1 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
          let result := (w__4 : (BitVec fmt.bits))
          (pure ((done, result))))
      else
        (do
          if h : (type2 == FPType_SNaN) = true
          then
            (do
              let done : Bool := true
              let w__5 ← (( do (processNaN fmt op2 fpcr fpexc type2 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
              let result := (w__5 : (BitVec fmt.bits))
              (pure ((done, result))))
          else
            (do
              if h : (type1 == FPType_QNaN) = true
              then
                (do
                  let done : Bool := true
                  let w__6 ← (( do (processNaN fmt op1 fpcr fpexc type1 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
                  let result := (w__6 : (BitVec fmt.bits))
                  (pure ((done, result))))
              else
                (do
                  if h : (type2 == FPType_QNaN) = true
                  then
                    (do
                      let done : Bool := true
                      let w__7 ← (( do (processNaN fmt op2 fpcr fpexc type2 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects
                        (BitVec fmt.bits) )
                      let result := (w__7 : (BitVec fmt.bits))
                      (pure ((done, result))))
                  else
                    (let done : Bool := false
                    let result : (BitVec fmt.bits) :=
                      (Sail.BitVec.castWidth (Zeros (n := fmt.bits)))
                    (pure ((done, result))))))))

def processNaNs3 (fmt : Format) (type1 type2 type3 : FPType)
    (op1 op2 op3 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    Effects (Bool × BitVec fmt.bits) := do
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (Effects.sample 1025 (Undef.bits fmt.bits) trivial)) ) : Effects
      (BitVec fmt.bits) )
  let op1_nan : Bool := ((BEq.beq type1 FPType_SNaN) || (BEq.beq type1 FPType_QNaN))
  let op2_nan : Bool := ((BEq.beq type2 FPType_SNaN) || (BEq.beq type2 FPType_QNaN))
  let op3_nan : Bool := ((BEq.beq type3 FPType_SNaN) || (BEq.beq type3 FPType_QNaN))
  let altfp ← (( do
    (pure ((← do
          Effects.alternateFP) && (((_get_FPCRType_AH fpcr) == 1#1) : Bool))) ) : Effects Bool )
  let type_nan ← (( do (Effects.sample 1026 (Undef.model .«FPType») fpTypeSafe) ) : Effects
    ModelGen.«FPType».ty )
  let chosen_nan : FPType :=
    (if ((((BEq.beq type1 FPType_SNaN) || (BEq.beq type2 FPType_SNaN)) || (BEq.beq type3
             FPType_SNaN)) : Bool)
      then FPType_SNaN
      else FPType_QNaN)
  have type_nan_valid : IsNaN chosen_nan := by
    dsimp [chosen_nan]
    split <;> simp only [IsNaN, true_or, or_true]
  let done ← (( do (Effects.sample 1027 Undef.bool trivial) ) : Effects Bool )
  if ((((altfp && op1_nan) && op2_nan) && op3_nan) : Bool)
  then
    (do
      let done : Bool := true
      let w__3 ← (( do (processNaN fmt op2 fpcr fpexc chosen_nan (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
      let result := (w__3 : (BitVec fmt.bits))
      (pure ((done, result))))
  else
    (do
      if (((altfp && op2_nan) && (op1_nan || op3_nan)) : Bool)
      then
        (do
          let done : Bool := true
          let w__4 ← (( do (processNaN fmt op2 fpcr fpexc chosen_nan (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
          let result := (w__4 : (BitVec fmt.bits))
          (pure ((done, result))))
      else
        (do
          if (((altfp && op3_nan) && op1_nan) : Bool)
          then
            (do
              let done : Bool := true
              let w__5 ← (( do (processNaN fmt op3 fpcr fpexc chosen_nan (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
              let result := (w__5 : (BitVec fmt.bits))
              (pure ((done, result))))
          else
            (do
              if h : (type1 == FPType_SNaN) = true
              then
                (do
                  let done : Bool := true
                  let w__6 ← (( do (processNaN fmt op1 fpcr fpexc type1 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
                  let result := (w__6 : (BitVec fmt.bits))
                  (pure ((done, result))))
              else
                (do
                  if h : (type2 == FPType_SNaN) = true
                  then
                    (do
                      let done : Bool := true
                      let w__7 ← (( do (processNaN fmt op2 fpcr fpexc type2 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects
                        (BitVec fmt.bits) )
                      let result := (w__7 : (BitVec fmt.bits))
                      (pure ((done, result))))
                  else
                    (do
                      if h : (type3 == FPType_SNaN) = true
                      then
                        (do
                          let done : Bool := true
                          let w__8 ← (( do (processNaN fmt op3 fpcr fpexc type3 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects
                            (BitVec fmt.bits) )
                          let result := (w__8 : (BitVec fmt.bits))
                          (pure ((done, result))))
                      else
                        (do
                          if h : (type1 == FPType_QNaN) = true
                          then
                            (do
                              let done : Bool := true
                              let w__9 ← (( do (processNaN fmt op1 fpcr fpexc type1 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects
                                (BitVec fmt.bits) )
                              let result := (w__9 : (BitVec fmt.bits))
                              (pure ((done, result))))
                          else
                            (do
                              if h : (type2 == FPType_QNaN) = true
                              then
                                (do
                                  let done : Bool := true
                                  let w__10 ← (( do (processNaN fmt op2 fpcr fpexc type2 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
                                  let result := (w__10 : (BitVec fmt.bits))
                                  (pure ((done, result))))
                              else
                                (do
                                  if h : (type3 == FPType_QNaN) = true
                                  then
                                    (do
                                      let done : Bool := true
                                      let w__11 ← (( do (processNaN fmt op3 fpcr fpexc type3 (by
                        first
                        | exact type_nan_valid
                        | exact Or.inl (kind_eq h)
                        | exact Or.inr (kind_eq h))) ) : Effects (BitVec fmt.bits) )
                                      let result := (w__11 : (BitVec fmt.bits))
                                      (pure ((done, result))))
                                  else
                                    (let done : Bool := false
                                    let result : (BitVec fmt.bits) :=
                                      (Sail.BitVec.castWidth (Zeros
                                        (n := fmt.bits)))
                                    (pure ((done, result))))))))))))

private theorem sail_dif {α : Type} (p : Prop) [Decidable p]
    (yes : p → Effects α) (no : ¬ p → Effects α) :
    (if h : p then yes h else no h).sail = if h : p then (yes h).sail else (no h).sail := by
  split <;> simp_all only [dif_pos, dif_neg]

private theorem alternateFlag (ah : Bool) :
    (do
      let alternate ← Effects.alternateModel
      pure (alternate && ah) : SailM Bool) =
    (do
      let alternate ← HaveAltFP ()
      if alternate then
        let a32 ← UsingAArch32 ()
        pure (!a32 && ah)
      else pure false : SailM Bool) := by
  simp only [Effects.alternateModel, bind_assoc]
  congr 1
  funext alternate
  cases alternate <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
    pure_bind, bind_assoc, Bool.false_and]

theorem processDenorms_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (type1 type2 :
      FPType) (fpcr : BitVec 64) :
    (processDenorms fmt type1 type2 fpcr).sail = FPProcessDenorms type1 type2 fmt.bits fpcr := by
  cases fmt <;> simp only [processDenorms, FPProcessDenorms, Effects.sail_bind_effect,
    Effects.sail_alternateFP, Effects.alternateModel, alternateFlag, Effects.sail_if,
    Effects.sail_signal, pure_sail, pure_bind, bind_assoc, Format.bits, Bool.false_and] <;>
    (apply congrArg (HaveAltFP () >>= ·); funext x; cases x <;>
      simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pure_bind, bind_assoc,
        Bool.false_and])

theorem processDenorms3_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (type1 type2 type3 :
      FPType) (fpcr : BitVec 64) :
    (processDenorms3 fmt type1 type2 type3 fpcr).sail = FPProcessDenorms3 type1 type2 type3
      fmt.bits fpcr := by
  cases fmt <;> simp only [processDenorms3, FPProcessDenorms3, Effects.sail_bind_effect,
    Effects.sail_alternateFP, Effects.alternateModel, alternateFlag, Effects.sail_if,
    Effects.sail_signal, pure_sail, pure_bind, bind_assoc, Format.bits, Bool.false_and] <;>
    (apply congrArg (HaveAltFP () >>= ·); funext x; cases x <;>
      simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pure_bind, bind_assoc,
        Bool.false_and])

private theorem bind_congr_right {α β : Type} (m : SailM α)
    {k l : α → SailM β} (same : ∀ x, k x = l x) :
    (m >>= k) = (m >>= l) := congrArg (m >>= ·) (funext same)

private theorem estatem_pure_bind {α β : Type} (x : α) (k : α → SailM β) :
    (EStateM.pure x >>= k) = k x := rfl

private theorem estatem_bind_pure {α : Type} (m : SailM α) :
    (m >>= EStateM.pure) = m := bind_pure m

theorem processNaNs_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (type1 type2 : FPType)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (processNaNs fmt type1 type2 op1 op2 fpcr fpexc).sail =
      FPProcessNaNs__1 type1 type2 op1 op2 fpcr fpexc := by
  cases fmt <;>
    simp (config := {decide := true}) only [processNaNs, FPProcessNaNs__1, processNaN_sail .half,
      processNaN_sail .single, processNaN_sail .double,
      Effects.sail_bind_effect, Effects.sail_alternateFP, alternateFlag,
      Effects.sample, Effects.sail, Effects.sail_pure, Effects.sail_if, Effects.sail_map_effect,
        sail_dif, pure_sail,
      Undef.run, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      dite_eq_ite, map_eq_pure_bind, pure_bind, estatem_pure_bind, estatem_bind_pure, bind_assoc,
        bind_pure, Bool.false_and]

private theorem testNoNaN (kind : FPType)
    (signaling : (kind == FPType_SNaN) ≠ true) (quiet : (kind == FPType_QNaN) ≠ true) :
    ¬ IsNaN kind := by
  rintro (rfl | rfl)
  · exact signaling rfl
  · exact quiet rfl

private theorem then_returns {α β : Type} (m : Effects α) (k : α → Effects β)
    {p : β → Prop} (next : ∀ x, (k x).Returns p) : (m >>= k).Returns p :=
  Effects.returns_bind (Effects.returns_all m) (fun x _ => next x)

theorem processNaNs_returns (fmt : Format) (type1 type2 : FPType)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (processNaNs fmt type1 type2 op1 op2 fpcr fpexc).Returns
      (fun p => p.1 = false → ¬ IsNaN type1 ∧ ¬ IsNaN type2) := by
  unfold processNaNs
  iterate 3 (apply then_returns; intro)
  dsimp only
  repeat' first
    | (apply then_returns; intro)
    | split
  all_goals
    first
    | exact fun h => Bool.noConfusion h
    | exact fun _ => ⟨testNoNaN _ (by assumption) (by assumption),
        testNoNaN _ (by assumption) (by assumption)⟩

theorem processNaNs3_returns (fmt : Format) (type1 type2 type3 : FPType)
    (op1 op2 op3 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (processNaNs3 fmt type1 type2 type3 op1 op2 op3 fpcr fpexc).Returns
      (fun p => p.1 = false → ¬ IsNaN type1 ∧ ¬ IsNaN type2 ∧ ¬ IsNaN type3) := by
  unfold processNaNs3
  iterate 4 (apply then_returns; intro)
  repeat' first
    | (apply then_returns; intro)
    | split
  all_goals
    first
    | exact fun h => Bool.noConfusion h
    | exact fun _ => ⟨testNoNaN _ (by assumption) (by assumption),
        testNoNaN _ (by assumption) (by assumption),
        testNoNaN _ (by assumption) (by assumption)⟩

private theorem sail_fpType_sample
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (site : Nat)  :
    (Effects.sample site (Undef.model .«FPType») fpTypeSafe).sail =
      (do let label ← occLabel site; undefined_FPType label ()) :=
  Effects.sail_sample site (Undef.model .«FPType») fpTypeSafe

theorem processNaNs3_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (type1 type2 type3 :
      FPType)
    (op1 op2 op3 : BitVec fmt.bits) (fpcr : BitVec 64) (fpexc : Bool) :
    (processNaNs3 fmt type1 type2 type3 op1 op2 op3 fpcr fpexc).sail =
      FPProcessNaNs3__1 type1 type2 type3 op1 op2 op3 fpcr fpexc := by
  cases fmt <;>
    simp (config := {decide := true}) only [processNaNs3, FPProcessNaNs3__1, processNaN_sail .half,
      processNaN_sail .single, processNaN_sail .double,
      Effects.sail_bind_effect, Effects.sail_alternateFP, alternateFlag,
       Effects.sample, Effects.sail, Effects.sail_pure, Effects.sail_if, Effects.sail_map_effect,
         sail_dif,
        pure_sail,
      Undef.run, modelGen_run_FPType, Format.bits, Sail.BitVec.length, Sail.BitVec.castWidth_eq,
      ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      dite_eq_ite, map_eq_pure_bind, pure_bind, estatem_pure_bind, estatem_bind_pure, bind_assoc,
        bind_pure, Bool.false_and] <;>
    (apply bind_congr_right (occLabel 1025); intro initialLabel
     apply bind_congr_right (undefined_bitvector_at initialLabel _); intro initialized
     apply bind_congr_right (HaveAltFP ()); intro supports
     apply bind_congr_right; intro alternate
     
     dsimp only [modelGen_ty_FPType]
     iterate 4 (apply bind_congr_right; intro)
     cases alternate) <;>
    simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;>
    repeat' (first | rfl | (split <;> rename_i hguard <;>
      try simp only [hguard, dif_pos, dif_neg, ↓reduceIte, processNaN_sail]))


end IsaWitness.ModelIface.Decode.FormsStep.FpSpecial
