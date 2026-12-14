/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.FpExecution

/-!
# Scalar FP primitives and unpacking (`FormsStep`, D963)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions FPType FPExc
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IsaWitness.ModelIface.Decode.FormsStep.FpUnpack

def exponentBits : Format → Nat
  | .half => 5
  | .single => 8
  | .double => 11

def fractionBits (f : Format) : Nat := f.bits - (exponentBits f) - 1

def pack (f : Format) (sign : BitVec 1) (exp : BitVec (exponentBits f))
    (fraction : BitVec (fractionBits f)) : BitVec f.bits :=
  Sail.BitVec.castWidth ((sign +++ exp) +++ fraction)

def zero (f : Format) (sign : BitVec 1) : BitVec f.bits := pack f sign 0 0

def infinity (f : Format) (sign : BitVec 1) : BitVec f.bits :=
  pack f sign (BitVec.allOnes _) 0

def maxNormal (f : Format) (sign : BitVec 1) : BitVec f.bits :=
  pack f sign (Sail.BitVec.castWidth (BitVec.allOnes ((exponentBits f) - 1) +++ 0#1))
    (BitVec.allOnes _)

def rounding (fpcr : BitVec 64) : FPRounding :=
  match (_get_FPCRType_RMode fpcr).toNat with
  | 0 => .FPRounding_TIEEVEN
  | 1 => .FPRounding_POSINF
  | 2 => .FPRounding_NEGINF
  | _ => .FPRounding_ZERO

def nanBits (f : Format) (sign : BitVec 1) : BitVec f.bits :=
  pack f sign (BitVec.allOnes _)
    (Sail.BitVec.castWidth (1#1 +++ (0 : BitVec ((fractionBits f) - 1))))

def defaultNaN (f : Format) (fpcr : BitVec 64) : Effects (BitVec f.bits) := do
  let alt ← Effects.alternateFP
  pure (nanBits f (if alt then _get_FPCRType_AH fpcr else 0#1))

theorem zero_run (f : Format) (sign : BitVec 1) (s : State) :
    FPZero sign f.bits s = .ok (zero f sign) s := by
  cases f <;> rfl

theorem infinity_run (f : Format) (sign : BitVec 1) (s : State) :
    FPInfinity sign f.bits s = .ok (infinity f sign) s := by
  cases f <;> rfl

theorem maxNormal_run (f : Format) (sign : BitVec 1) (s : State) :
    FPMaxNormal sign f.bits s = .ok (maxNormal f sign) s := by
  cases f <;> rfl

theorem rounding_run (fpcr : BitVec 64) (s : State) :
    FPRoundingMode fpcr s = .ok (rounding fpcr) s := by
  unfold FPRoundingMode rounding
  rcases format_cases (_get_FPCRType_RMode fpcr) with h | h | h | h <;> rw [h] <;> rfl

theorem defaultNaN_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    (f : Format) (fpcr : BitVec 64) :
    (defaultNaN f fpcr).sail = FPDefaultNaN__1 fpcr f.bits := by
  cases f <;>
    simp (config := {decide := true}) only [FPDefaultNaN__1, defaultNaN, Effects.sail_bind_effect,
      Effects.sail_pure, Effects.sail_alternateFP, Effects.alternateModel, Format.bits,
      ArmFull.assert, PreSail.assert] <;> rfl

variable {real : Type} [SailReal real]

theorem fpTypeSafe : (Undef.model .«FPType»).Safe := by
  intro label s
  exact ⟨_, rfl⟩

private theorem modelGen_run_FPType (l : ChoiceLabel) :
    ModelGen.run .«FPType» l = undefined_FPType l () := rfl

def unpackBits (fmt : Format) (fpval : (BitVec fmt.bits)) (fpcr_in : (BitVec 64)) (fpexc : Bool)
  (isbfloat16 : Bool) : Effects (FPType × (BitVec 1) × real) := do
  let exp16 ← (( do (Effects.sample 900 (Undef.bits 5) trivial) ) : Effects (BitVec 5) )
  let exp64 ← (( do (Effects.sample 901 (Undef.bits 11) trivial) ) : Effects (BitVec 11) )
  let frac16 ← (( do (Effects.sample 902 (Undef.bits 10) trivial) ) : Effects (BitVec 10) )
  let frac64 ← (( do (Effects.sample 903 (Undef.bits 52) trivial) ) : Effects (BitVec 52) )
  let fpcr : FPCRType := fpcr_in
  let altfp ← (( do
    Effects.alternateFP ) : Effects Bool )
  let fiz : Bool := (altfp && ((_get_FPCRType_FIZ fpcr) == 1#1))
  let fz : Bool :=
    (((_get_FPCRType_FZ fpcr) == 1#1) && (! (altfp && ((_get_FPCRType_AH fpcr) == 1#1))))
  let value_name ← (( do (Effects.sample 904 (Undef.real : Undef real) trivial) ) : Effects real )
  let sign ← (( do (Effects.sample 905 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let fptype ← (( do (Effects.sample 906 (Undef.model .«FPType») fpTypeSafe) ) : Effects FPType )
  let (fptype, sign, value_name) ← (( do
    if ((((Sail.BitVec.length fpval) == 16) && (! isbfloat16)) : Bool)
    then
      (let sign : (BitVec 1) := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access fpval 15)]))
      let exp16 : (BitVec 5) := (Sail.BitVec.extractLsb fpval 14 10)
      let frac16 : (BitVec 10) := (Sail.BitVec.extractLsb fpval 9 0)
      let (fptype, value_name) : (FPType × real) :=
        if ((IsZero exp16) : Bool)
        then
          (let (fptype, value_name) : (FPType × real) :=
            if (((IsZero frac16) || ((_get_FPCRType_FZ16 fpcr) == 1#1)) : Bool)
            then
              (let fptype : FPType := FPType_Zero
              let value_name : real := (0)
              (fptype, value_name))
            else
              (let fptype : FPType := FPType_Denormal
              let value_name : real :=
                (mult_real (real_power (2) (Neg.neg 14))
                  (mult_real (to_real (BitVec.toNat frac16)) (real_power (2) (Neg.neg 10))))
              (fptype, value_name))
          (fptype, value_name))
        else
          (let (fptype, value_name) : (FPType × real) :=
            if (((IsOnes exp16) && ((_get_FPCRType_AHP fpcr) == 0#1)) : Bool)
            then
              (let (fptype, value_name) : (FPType × real) :=
                if ((IsZero frac16) : Bool)
                then
                  (let fptype : FPType := FPType_Infinity
                  let value_name : real := (real_power (2) 1000000)
                  (fptype, value_name))
                else
                  (let fptype : FPType :=
                    if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access frac16 9)])) == 1#1) :
                    Bool)
                    then FPType_QNaN
                    else FPType_SNaN
                  let value_name : real := (0)
                  (fptype, value_name))
              (fptype, value_name))
            else
              (let fptype : FPType := FPType_Nonzero
              let value_name : real :=
                (mult_real (real_power (2) ((BitVec.toNat exp16) -i 15))
                  (add_real (1)
                    (mult_real (to_real (BitVec.toNat frac16)) (real_power (2) (Neg.neg 10)))))
              (fptype, value_name))
          (fptype, value_name))
      (pure ((fptype, sign, value_name))))
    else
      (do
        if ((((Sail.BitVec.length fpval) == 32) || isbfloat16) : Bool)
        then
          (do
            let exp32 ← (( do (Effects.sample 907 (Undef.bits 8) trivial) ) : Effects (BitVec 8) )
            let frac32 ← (( do (Effects.sample 908 (Undef.bits 23) trivial) ) : Effects
              (BitVec 23) )
            let (exp32, frac32, sign) : ((BitVec 8) × (BitVec 23) × (BitVec 1)) :=
              if (isbfloat16 : Bool)
              then
                (let sign : (BitVec 1) :=
                  (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access fpval 15)]))
                let exp32 : (BitVec 8) := (Sail.BitVec.extractLsb fpval 14 7)
                let frac32 : (BitVec 23) :=
                  ((Sail.BitVec.extractLsb fpval 6 0) +++ (Zeros (n := 16)))
                (exp32, frac32, sign))
              else
                (let sign : (BitVec 1) :=
                  (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access fpval 31)]))
                let exp32 : (BitVec 8) := (Sail.BitVec.extractLsb fpval 30 23)
                let frac32 : (BitVec 23) := (Sail.BitVec.extractLsb fpval 22 0)
                (exp32, frac32, sign))
            let (fptype, value_name) ← (( do
              if ((IsZero exp32) : Bool)
              then
                (do
                  if ((IsZero frac32) : Bool)
                  then
                    (let fptype : FPType := FPType_Zero
                    let value_name : real := (0)
                    (pure ((fptype, value_name))))
                  else
                    (do
                      if ((fz || fiz) : Bool)
                      then
                        (do
                          let fptype : FPType := FPType_Zero
                          let value_name : real := (0)
                          if (fz : Bool)
                          then
                            (do
                              if (fpexc : Bool)
                              then
                                (do
                                  (Effects.signal FPExc_InputDenorm fpcr))
                              else (pure (())))
                          else (pure (()))
                          (pure ((fptype, value_name))))
                      else
                        (let fptype : FPType := FPType_Denormal
                        let value_name : real :=
                          (mult_real (real_power (2) (Neg.neg 126))
                            (mult_real (to_real (BitVec.toNat frac32)) (real_power (2) (Neg.neg
                    23))))
                        (pure ((fptype, value_name))))))
              else
                (let (fptype, value_name) : (FPType × real) :=
                  if ((IsOnes exp32) : Bool)
                  then
                    (let (fptype, value_name) : (FPType × real) :=
                      if ((IsZero frac32) : Bool)
                      then
                        (let fptype : FPType := FPType_Infinity
                        let value_name : real := (real_power (2) 1000000)
                        (fptype, value_name))
                      else
                        (let fptype : FPType :=
                          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access frac32 22)])) ==
                    1#1) : Bool)
                          then FPType_QNaN
                          else FPType_SNaN
                        let value_name : real := (0)
                        (fptype, value_name))
                    (fptype, value_name))
                  else
                    (let fptype : FPType := FPType_Nonzero
                    let value_name : real :=
                      (mult_real (real_power (2) ((BitVec.toNat exp32) -i 127))
                        (add_real (1)
                          (mult_real (to_real (BitVec.toNat frac32)) (real_power (2) (Neg.neg
                    23)))))
                    (fptype, value_name))
                (pure ((fptype, value_name)))) ) : Effects (FPType × real) )
            (pure ((fptype, sign, value_name))))
        else
          (do
            let sign : (BitVec 1) := (BitVec.setWidth 1 (BitVec.join1 [(BitVec.access fpval 63)]))
            let exp64 : (BitVec 11) := (Sail.BitVec.extractLsb fpval 62 52)
            let frac64 : (BitVec 52) := (Sail.BitVec.extractLsb fpval 51 0)
            let (fptype, value_name) ← (( do
              if ((IsZero exp64) : Bool)
              then
                (do
                  if ((IsZero frac64) : Bool)
                  then
                    (let fptype : FPType := FPType_Zero
                    let value_name : real := (0)
                    (pure ((fptype, value_name))))
                  else
                    (do
                      if ((fz || fiz) : Bool)
                      then
                        (do
                          let fptype : FPType := FPType_Zero
                          let value_name : real := (0)
                          if (fz : Bool)
                          then
                            (do
                              if (fpexc : Bool)
                              then
                                (do
                                  (Effects.signal FPExc_InputDenorm fpcr))
                              else (pure (())))
                          else (pure (()))
                          (pure ((fptype, value_name))))
                      else
                        (let fptype : FPType := FPType_Denormal
                        let value_name : real :=
                          (mult_real (real_power (2) (Neg.neg 1022))
                            (mult_real (to_real (BitVec.toNat frac64)) (real_power (2) (Neg.neg
                    52))))
                        (pure ((fptype, value_name))))))
              else
                (let (fptype, value_name) : (FPType × real) :=
                  if ((IsOnes exp64) : Bool)
                  then
                    (let (fptype, value_name) : (FPType × real) :=
                      if ((IsZero frac64) : Bool)
                      then
                        (let fptype : FPType := FPType_Infinity
                        let value_name : real := (real_power (2) 1000000)
                        (fptype, value_name))
                      else
                        (let fptype : FPType :=
                          if (((BitVec.setWidth 1 (BitVec.join1 [(BitVec.access frac64 51)])) ==
                    1#1) : Bool)
                          then FPType_QNaN
                          else FPType_SNaN
                        let value_name : real := (0)
                        (fptype, value_name))
                    (fptype, value_name))
                  else
                    (let fptype : FPType := FPType_Nonzero
                    let value_name : real :=
                      (mult_real (real_power (2) ((BitVec.toNat exp64) -i 1023))
                        (add_real (1)
                          (mult_real (to_real (BitVec.toNat frac64)) (real_power (2) (Neg.neg
                    52)))))
                    (fptype, value_name))
                (pure ((fptype, value_name)))) ) : Effects (FPType × real) )
            (pure ((fptype, sign, value_name))))) ) : Effects (FPType × (BitVec 1) × real) )
  let value_name : real :=
    if ((sign == 1#1) : Bool)
    then (neg_real value_name)
    else value_name
  let value_name := value_name
  (pure ((fptype, sign, value_name)))

theorem unpackBits_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (fpval : (BitVec
      fmt.bits)) (fpcr_in : (BitVec 64)) (fpexc : Bool) (isbfloat16 : Bool) :
    (unpackBits fmt fpval fpcr_in fpexc isbfloat16).sail = FPUnpackBase__1 fpval fpcr_in fpexc
      isbfloat16 := by
  cases fmt <;>
    simp (config := {decide := true}) only [unpackBits, FPUnpackBase__1, Effects.sail_bind_effect,
    Effects.sail_pure, Effects.sail_if, Effects.sail_sample, Undef.run, modelGen_run_FPType,
      Effects.sail_alternateFP, Effects.alternateModel, Effects.sail_signal, Bool.false_eq_true,
      ↓reduceIte, ArmFull.assert, PreSail.assert, Sail.BitVec.length, Format.bits]
  all_goals rfl


def unpackBase (fmt : Format) (fpval : (BitVec fmt.bits)) (fpcr : (BitVec 64)) (fpexc : Bool) :
  Effects (FPType × (BitVec 1) × real) := do
  let fp_type ← (( do (Effects.sample 909 (Undef.model .«FPType») fpTypeSafe) ) : Effects FPType )
  let sign ← (( do (Effects.sample 910 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let value_name ← (( do (Effects.sample 911 (Undef.real : Undef real) trivial) ) : Effects real )
  let isbfloat16 : Bool := false
  let w__0 ← (( do (unpackBits fmt fpval fpcr fpexc isbfloat16) ) : Effects
    (FPType × (BitVec 1) × real) )
  let (tup__0, tup__1, tup__2) := (w__0 : (FPType × (BitVec 1) × real))
  let fp_type : FPType := tup__0
  let sign : (BitVec 1) := tup__1
  let value_name : real := tup__2
  (pure ((fp_type, sign, value_name)))

theorem unpackBase_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (fpval : (BitVec
      fmt.bits)) (fpcr : (BitVec 64)) (fpexc : Bool) :
    (unpackBase fmt fpval fpcr fpexc).sail = FPUnpackBase fpval fpcr fpexc := by
  simp (config := {decide := true}) only [unpackBase, FPUnpackBase, Effects.sail_bind_effect,
    Effects.sail_pure, Effects.sail_if, Effects.sail_sample, Undef.run, modelGen_run_FPType,
      unpackBits_sail]
  all_goals rfl


def unpack (fmt : Format) (fpval : (BitVec fmt.bits)) (fpcr_in : (BitVec 64)) : Effects (FPType ×
  (BitVec 1) × real) := do
  let fp_type ← (( do (Effects.sample 912 (Undef.model .«FPType») fpTypeSafe) ) : Effects FPType )
  let sign ← (( do (Effects.sample 913 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let value_name ← (( do (Effects.sample 914 (Undef.real : Undef real) trivial) ) : Effects real )
  let fpcr : FPCRType := fpcr_in
  let fpcr : FPCRType := (Sail.BitVec.updateSubrange fpcr 26 26 0#1)
  let fpexc : Bool := true
  let w__0 ← (( do (unpackBase fmt fpval fpcr fpexc) ) : Effects (FPType × (BitVec 1) × real) )
  let (tup__0, tup__1, tup__2) := (w__0 : (FPType × (BitVec 1) × real))
  let fp_type : FPType := tup__0
  let sign : (BitVec 1) := tup__1
  let value_name : real := tup__2
  (pure ((fp_type, sign, value_name)))

theorem unpack_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (fpval : (BitVec
      fmt.bits)) (fpcr_in : (BitVec 64)) :
    (unpack fmt fpval fpcr_in).sail = FPUnpack fpval fpcr_in := by
  simp (config := {decide := true}) only [unpack, FPUnpack, Effects.sail_bind_effect,
    Effects.sail_pure, Effects.sail_if, Effects.sail_sample, Undef.run, modelGen_run_FPType,
      unpackBits_sail, unpackBase_sail]
  all_goals rfl


def unpackWithExceptions (fmt : Format) (fpval : (BitVec fmt.bits)) (fpcr_in : (BitVec 64)) (fpexc
  : Bool) : Effects (FPType × (BitVec 1) × real) := do
  let fp_type ← (( do (Effects.sample 915 (Undef.model .«FPType») fpTypeSafe) ) : Effects FPType )
  let sign ← (( do (Effects.sample 916 (Undef.bits 1) trivial) ) : Effects (BitVec 1) )
  let value_name ← (( do (Effects.sample 917 (Undef.real : Undef real) trivial) ) : Effects real )
  let fpcr : FPCRType := fpcr_in
  let fpcr : FPCRType := (Sail.BitVec.updateSubrange fpcr 26 26 0#1)
  let w__0 ← (( do (unpackBase fmt fpval fpcr fpexc) ) : Effects (FPType × (BitVec 1) × real) )
  let (tup__0, tup__1, tup__2) := (w__0 : (FPType × (BitVec 1) × real))
  let fp_type : FPType := tup__0
  let sign : (BitVec 1) := tup__1
  let value_name : real := tup__2
  (pure ((fp_type, sign, value_name)))

theorem unpackWithExceptions_sail
    [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts] (fmt : Format) (fpval : (BitVec
      fmt.bits)) (fpcr_in : (BitVec 64)) (fpexc : Bool) :
    (unpackWithExceptions fmt fpval fpcr_in fpexc).sail = FPUnpack__1 fpval fpcr_in fpexc := by
  simp (config := {decide := true}) only [unpackWithExceptions, FPUnpack__1,
    Effects.sail_bind_effect,
    Effects.sail_pure, Effects.sail_if, Effects.sail_sample, Undef.run, modelGen_run_FPType,
      unpackBits_sail, unpackBase_sail, unpack_sail]
  all_goals rfl


end IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
