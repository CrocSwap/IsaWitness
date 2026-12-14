/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.ScalarFpArith

/-!
# `FormsStep` for `ScalarFP` min/max forms: `FMAX`, `FMAXNM`, `FMIN`, `FMINNM` (D963)
-/

@[expose] public noncomputable section
open Sail Sail.SailReal Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open FPType FPExc FPRounding
open IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.FpKit
open IsaWitness.ModelIface.Decode.FormsStep.FpException
open IsaWitness.ModelIface.Decode.FormsStep.FpEffects
open IsaWitness.ModelIface.Decode.FormsStep.FpExecution
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpack
open IsaWitness.ModelIface.Decode.FormsStep.FpSpecial
open IsaWitness.ModelIface.Decode.FormsStep.FpRealLaws
open IsaWitness.ModelIface.Decode.FormsStep.FpBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpRound
open IsaWitness.ModelIface.Decode.FormsStep.FpUnpackBounds
open IsaWitness.ModelIface.Decode.FormsStep.FpArithValue
open IsaWitness.ModelIface.Decode.FormsStep.ScalarFpArith
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.ScalarFpMinMax
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hEodM : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hAE : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hDraw : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
variable [hMG0 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part0.Facts]
variable [hMG1 : IsaWitness.ModelIface.ModelFacts.Model.ModelGenRun.Part1.Facts]
variable [hVS : IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]

private theorem estatem_pure_bind {α β : Type} (x : α) (k : α → SailM β) :
    (EStateM.pure x >>= k) = k x := rfl

private theorem estatem_bind_pure {α : Type} (m : SailM α) :
    (m >>= EStateM.pure) = m := bind_pure m

private theorem modelGen_run_FPType (l : ChoiceLabel) :
    ModelGen.run .«FPType» l = undefined_FPType l () := rfl

variable {real : Type} [SailReal real] [SailReal.Laws real]

abbrev Operand (R : Type) := FPType × BitVec 1 × R

abbrev Checked (R : Type) [SailReal R] [SailReal.Laws R] :=
  {p : Operand R // checkedOperand (p.1, p.2.2)}

def isNaN (kind : FPType) : Bool :=
  kind == FPType_SNaN || kind == FPType_QNaN

def wins (minimum : Bool) (a b : real) : Bool :=
  if minimum then lt_real a b else gt_real a b

def select (minimum : Bool) (a b : Checked real) : Checked real :=
  if wins minimum a.val.2.2 b.val.2.2 then a else b

def adjustFPCR (alternate : Bool) (fpcr : BitVec 64) : BitVec 64 :=
  if alternate then
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange fpcr 24 24 0#1) 19 19 0#1
  else fpcr

def zeroSign (minimum : Bool) (a b : BitVec 1) : BitVec 1 :=
  if minimum then a ||| b else a &&& b

def prefixSites (minimum : Bool) : List Nat :=
  if minimum then [999, 1000, 1001, 1002, 1003, 1004, 1005, 1006]
  else [985, 986, 987, 988, 989, 990, 991, 992, 993]

def finishSites (minimum : Bool) : List Nat :=
  if minimum then [1007, 1008, 1009, 1010] else [994, 995, 996]

def numberSites (minimum : Bool) : List Nat :=
  if minimum then [1011, 1012] else [997, 998]

def numericNaN (kind : FPType) : Bool :=
  kind == FPType_QNaN || kind == FPType_SNaN

def alternateControl (fpcr : BitVec 64) : Effects Bool := do
  let alt ← Effects.alternateFP
  pure (alt && _get_FPCRType_AH fpcr == 1#1)

def substitute (fmt : Format) (minimum alternate : Bool) (a b : FPType)
    (op1 op2 : BitVec fmt.bits) : BitVec fmt.bits × BitVec fmt.bits :=
  if alternate && numericNaN a && numericNaN b then (op1, op2)
  else
    let replacement := infinity fmt (if minimum then 0#1 else 1#1)
    if a == FPType_QNaN && b != FPType_QNaN then (replacement, op2)
    else if a != FPType_QNaN && b == FPType_QNaN then (op1, replacement)
    else (op1, op2)

def operation (minimum numeric : Bool) : FPMaxMinOp :=
  if minimum then
    if numeric then .FPMaxMinOp_MINNUM else .FPMaxMinOp_MIN
  else if numeric then .FPMaxMinOp_MAXNUM else .FPMaxMinOp_MAX

def model (fmt : Format) (minimum numeric : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_float_arithmetic_max_min (real := real) d.val fmt.bits m.val n.val
    (operation minimum numeric)

variable {real : Type} [SailReal real] [SailReal.Laws real]

private theorem select_val (minimum : Bool) (a b : Checked real) :
    (select minimum a b).val =
      if wins minimum a.val.2.2 b.val.2.2 then a.val else b.val := by
  unfold select
  split <;> rfl

theorem select_noNaN (minimum : Bool) (a b : Checked real)
    (left : ¬ IsNaN a.val.1) (right : ¬ IsNaN b.val.1) :
    ¬ IsNaN (select minimum a b).val.1 := by
  unfold select
  split
  · exact left
  · exact right

theorem kind_test (a b : FPType) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h

private theorem finite (kind : FPType) (nn : ¬ IsNaN kind) (ni : kind ≠ FPType_Infinity) :
    finiteType kind := by
  cases kind <;> simp_all [finiteType, IsNaN]

theorem roundInput (selected : Checked real) (nn : ¬ IsNaN selected.val.1)
    (ni : selected.val.1 ≠ FPType_Infinity) (nz : selected.val.1 ≠ FPType_Zero) : RoundInput
      selected.val.2.2 :=
  have good := finite _ nn ni
  ⟨selected.property.2 good nz,
    by
      obtain ⟨r⟩ := selected.property.1 good
      exact ⟨r.widen (by decide : (1280 : Nat) ≤ 8192)⟩⟩

def bumpAll {α : Type} (sites : List Nat) (next : Effects α) : Effects α :=
  sites.foldr Effects.bump next

def finish (fmt : Format) (minimum alternate : Bool)
    (a b : Checked real) (fpcr : BitVec 64)
    (hn : ¬ IsNaN a.val.1 ∧ ¬ IsNaN b.val.1) : Effects (BitVec fmt.bits) :=
  bumpAll (finishSites minimum) <| do
    let selected := select minimum a b
    let (used, bits) ←
      if hi : (selected.val.1 == FPType_Infinity) = true then pure (fpcr, infinity fmt
        selected.val.2.1)
      else if hz : (selected.val.1 == FPType_Zero) = true then
        pure (fpcr, zero fmt (zeroSign minimum a.val.2.1 b.val.2.1))
      else do
        let used := adjustFPCR alternate fpcr
        let bound := roundInput selected (select_noNaN minimum a b hn.1 hn.2)
          (fun h => hi ((kind_test _ _).mpr h)) (fun h => hz ((kind_test _ _).mpr h))
        let bits ← round fmt selected.val.2.2 bound (Sail.BitVec.updateSubrange used 26 26 0#1)
          (rounding fpcr) true
        pure (used, bits)
    processDenorms fmt a.val.1 b.val.1 used
    pure bits

def afterUnpack (fmt : Format) (minimum alternate : Bool)
    (a b : Checked real) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits)
      := do
  if alternate && a.val.1 == FPType_Zero && b.val.1 == FPType_Zero && a.val.2.1 != b.val.2.1 then
    pure (zero fmt b.val.2.1)
  else if alternate && (isNaN a.val.1 || isNaN b.val.1) then
    Effects.signal FPExc_InvalidOp fpcr
    pure (if b.val.1 == FPType_Zero then zero fmt b.val.2.1 else op2)
  else
    let nan ← (processNaNs fmt a.val.1 b.val.1 op1 op2 fpcr true).refineResult
      (processNaNs_returns fmt a.val.1 b.val.1 op1 op2 fpcr true)
    if done : nan.val.1 = false then
      finish fmt minimum alternate a b fpcr (nan.property done)
    else pure nan.val.2

def base (fmt : Format) (minimum alternate : Bool)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  bumpAll (prefixSites minimum) <| do
    let a ← (unpack (real := real) fmt op1 fpcr).refineResult (unpack_returns fmt op1 fpcr)
    let b ← (unpack (real := real) fmt op2 fpcr).refineResult (unpack_returns fmt op2 fpcr)
    afterUnpack fmt minimum alternate a b op1 op2 fpcr

def value (fmt : Format) (minimum numeric : Bool)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : Effects (BitVec fmt.bits) :=
  if numeric then
    bumpAll (numberSites minimum) <| do
      let a ← unpack (real := real) fmt op1 fpcr
      let b ← unpack (real := real) fmt op2 fpcr
      let alt ← alternateControl fpcr
      let pair ← (pure (substitute fmt minimum alt a.1 b.1 op1 op2) : Effects _)
      base fmt minimum false pair.1 pair.2 fpcr
  else do
    let alt ← alternateControl fpcr
    base fmt minimum alt op1 op2 fpcr

private def bumpModel {α : Type} (sites : List Nat) (next : SailM α) : SailM α :=
  sites.foldr (fun site tail => do let _ ← occLabel site; tail) next

private theorem bumpAll_sail {α : Type} (sites : List Nat) (next : Effects α) :
    (bumpAll sites next).sail = bumpModel sites next.sail := by
  induction sites with
  | nil => rfl
  | cons site sites ih =>
    change (Effects.bump site (bumpAll sites next)).sail = _
    change EStateM.bind (occLabel site) (fun _ => (bumpAll sites next).sail) = _
    rw [ih]
    rfl

private theorem pure_sail {α : Type} (x : α) :
    (pure x : Effects α).sail = (pure x : SailM α) := rfl

private theorem done_test (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide

private theorem zeroModel (fmt : Format) (sign : BitVec 1) :
    FPZero sign fmt.bits = (pure (zero fmt sign) : SailM _) :=
  funext (zero_run fmt sign)

private theorem infinityModel (fmt : Format) (sign : BitVec 1) :
    FPInfinity sign fmt.bits = (pure (infinity fmt sign) : SailM _) :=
  funext (infinity_run fmt sign)

private theorem fpNaNs (fmt : Format) (a b : FPType) (x y : BitVec fmt.bits) (fpcr : BitVec 64) :
    (processNaNs fmt a b x y fpcr true).sail = FPProcessNaNs a b x y fpcr := by
  rw [processNaNs_sail]
  rfl

private def finishModel (fmt : Format) (minimum alternate : Bool)
    (a b : Operand real) (fpcr : BitVec 64) : SailM (BitVec fmt.bits) :=
  bumpModel (finishSites minimum) <| do
    let selected := if wins minimum a.2.2 b.2.2 then a else b
    let selectedResult : SailM (BitVec 64 × BitVec fmt.bits) :=
      if selected.1 == FPType_Infinity then do
        let bits ← FPInfinity selected.2.1 fmt.bits
        pure (fpcr, Sail.BitVec.castWidth bits)
      else if selected.1 == FPType_Zero then do
        let bits ← FPZero (zeroSign minimum a.2.1 b.2.1) fmt.bits
        pure (fpcr, Sail.BitVec.castWidth bits)
      else do
        let rnd ← FPRoundingMode fpcr
        let used := adjustFPCR alternate fpcr
        let bits ← FPRound__2 (real := real) selected.2.2 used rnd true fmt.bits
        pure (used, Sail.BitVec.castWidth bits)
    selectedResult >>= fun (used, bits) => do
      FPProcessDenorms a.1 b.1 fmt.bits used
      pure bits

private theorem finish_sail (fmt : Format) (minimum alternate : Bool) (a b : Checked real)
    (fpcr : BitVec 64) (hn : ¬ IsNaN a.val.1 ∧ ¬ IsNaN b.val.1) :
    (finish fmt minimum alternate a b fpcr hn).sail =
      finishModel fmt minimum alternate a.val b.val fpcr := by
  unfold finish finishModel
  rw [bumpAll_sail]
  simp only [← select_val minimum a b, Effects.sail_bind_effect]
  congr 1
  split <;> rename_i hi
  · simp only [hi, ↓reduceIte, infinityModel, Sail.BitVec.castWidth_eq,
      Effects.sail_bind_effect, pure_sail, pure_bind, processDenorms_sail]
  · split <;> rename_i hz
    · simp only [hi, hz, ↓reduceIte, zeroModel, Sail.BitVec.castWidth_eq,
        Effects.sail_bind_effect, pure_sail, pure_bind, processDenorms_sail]
    · simp only [hi, hz, ↓reduceIte, Effects.sail_bind_effect,
        round_explicit_mode_sail _ _ _ _ _ _ (rounding_allowed fpcr), rounding_model,
        pure_sail, pure_bind, bind_assoc, Sail.BitVec.castWidth_eq, processDenorms_sail]

private def afterModel (fmt : Format) (minimum alternate : Bool)
    (a b : Operand real) (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : SailM (BitVec fmt.bits)
      := do
  if alternate && a.1 == FPType_Zero && b.1 == FPType_Zero && a.2.1 != b.2.1 then
    FPZero b.2.1 fmt.bits
  else if alternate && (isNaN a.1 || isNaN b.1) then
    FPProcessException FPExc_InvalidOp fpcr
    if b.1 == FPType_Zero then FPZero b.2.1 fmt.bits else pure op2
  else
    let (done, bits) ← FPProcessNaNs a.1 b.1 op1 op2 fpcr
    if !done then finishModel fmt minimum alternate a b fpcr
    else pure bits

private theorem after_sail (fmt : Format) (minimum alternate : Bool) (a b : Checked real)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    (afterUnpack fmt minimum alternate a b op1 op2 fpcr).sail =
      afterModel fmt minimum alternate a.val b.val op1 op2 fpcr := by
  unfold afterUnpack afterModel
  split <;> rename_i zeroPair
  · simp only [zeroPair, ↓reduceIte, zeroModel, pure_sail]
  · split <;> rename_i edge
    · simp only [zeroPair, edge, ↓reduceIte, Effects.sail_bind_effect, Effects.sail_signal,
        zeroModel, pure_sail]
      split <;> rfl
    · simp only [zeroPair, edge, ↓reduceIte, Effects.sail_bind_effect]
      rw [Effects.sail_refineResult_bind]
      · rw [fpNaNs]
      · rintro ⟨⟨done, bits⟩, valid⟩
        by_cases h : done = false
        · simpa only [h, done_test, ↓reduceDIte, ↓reduceIte] using
            finish_sail fmt minimum alternate a b fpcr (valid h)
        · simp (config := {decide := true}) only [h, done_test, ↓reduceDIte, ↓reduceIte, pure_sail]

private def baseModel (fmt : Format) (minimum alternate : Bool)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) : SailM (BitVec fmt.bits) :=
  bumpModel (prefixSites minimum) <| do
    let a ← FPUnpack (real := real) op1 fpcr
    let b ← FPUnpack (real := real) op2 fpcr
    afterModel fmt minimum alternate a b op1 op2 fpcr

private theorem unpack_refinement {α : Type} (fmt : Format) (bits : BitVec fmt.bits) (fpcr : BitVec
  64)
    (after : Checked real → Effects α) (original : Operand real → SailM α)
    (same : ∀ a, (after a).sail = original a.val) :
    ((unpack (real := real) fmt bits fpcr).refineResult (unpack_returns fmt bits fpcr) >>=
      after).sail =
      (FPUnpack (real := real) bits fpcr >>= original) := by
  rw [Effects.sail_bind_effect, Effects.sail_refineResult_bind _ _ _ _ same, unpack_sail]

private theorem base_sail (fmt : Format) (minimum alternate : Bool)
    (op1 op2 : BitVec fmt.bits) (fpcr : BitVec 64) :
    (base (real := real) fmt minimum alternate op1 op2 fpcr).sail =
      baseModel (real := real) fmt minimum alternate op1 op2 fpcr := by
  unfold base baseModel
  rw [bumpAll_sail]
  exact congrArg (bumpModel (prefixSites minimum))
    (unpack_refinement fmt op1 fpcr
      (fun a => (unpack (real := real) fmt op2 fpcr).refineResult (unpack_returns fmt op2 fpcr) >>=
        fun b => afterUnpack fmt minimum alternate a b op1 op2 fpcr)
      (fun a => FPUnpack (real := real) op2 fpcr >>= fun b => afterModel fmt minimum alternate a b
        op1 op2 fpcr)
      (fun a => unpack_refinement fmt op2 fpcr _ _ (fun b => after_sail fmt minimum alternate a b
        op1 op2 fpcr)))

private theorem discardType {α : Type} (label : ChoiceLabel) (next : SailM α) :
    (undefined_FPType label () >>= fun _ => next) = next := by funext s; rfl

private theorem discardRounding {α : Type} (label : ChoiceLabel) (next : SailM α) :
    (undefined_FPRounding label () >>= fun _ => next) = next := by funext s; rfl

private theorem discardBool {α : Type} (label : ChoiceLabel) (next : SailM α) :
    (undefined_bool_at label () >>= fun _ => next) = next := by funext s; rfl

private theorem discardBits {α : Type} (label : ChoiceLabel) (width : Nat) (next : SailM α) :
    (undefined_bitvector_at label width >>= fun _ => next) = next := by funext s; rfl

omit [SailReal.Laws real] in
private theorem discardReal {α : Type} (label : ChoiceLabel) (next : SailM α) :
    (undefined_real_at (R := real) label () >>= fun _ => next) = next := by funext s; rfl

omit [SailReal.Laws real] in
private theorem base_raw (fmt : Format) (minimum alternate : Bool) (a b : BitVec fmt.bits)
    (fpcr : BitVec 64) :
    baseModel (real := real) fmt minimum alternate a b fpcr =
      (if minimum then FPMin__1 (real := real) a b fpcr alternate
      else FPMax__1 (real := real) a b fpcr alternate) := by
  have width : ((Sail.BitVec.length b == 16) ||
    ((Sail.BitVec.length b == 32) || (Sail.BitVec.length b == 64))) = true := by cases fmt <;> rfl
  cases minimum <;>
    simp only [baseModel, afterModel, finishModel, bumpModel, prefixSites, finishSites, wins,
      zeroSign,
      adjustFPCR, isNaN, FPMax__1, FPMin__1, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      List.foldr_cons, List.foldr_nil, width, ArmFull.assert, PreSail.assert, Bool.not_true,
      map_eq_pure_bind, Sail.BitVec.castWidth_eq, pure_bind, bind_assoc, bind_pure,
        Sail.BitVec.length,
      discardType, discardRounding, discardBool, discardBits, discardReal] <;> rfl

private theorem substitute_sail (fmt : Format) (minimum alternate : Bool) (a b : FPType)
    (op1 op2 : BitVec fmt.bits) :
    (pure (substitute fmt minimum alternate a b op1 op2) : SailM (BitVec fmt.bits × BitVec
      fmt.bits)) =
      (do
        if !(alternate && numericNaN a && numericNaN b) then
          if a == FPType_QNaN && b != FPType_QNaN then
            let value ← FPInfinity (if minimum then 0#1 else 1#1) fmt.bits
            pure (Sail.BitVec.castWidth value, op2)
          else
            let value : SailM (BitVec fmt.bits) :=
              if a != FPType_QNaN && b == FPType_QNaN then
                FPInfinity (if minimum then 0#1 else 1#1) fmt.bits
              else pure op2
            value >>= fun v => pure (op1, v)
        else pure (op1, op2)) := by
  unfold substitute
  cases h : alternate && numericNaN a && numericNaN b <;>
    simp only [h, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      infinityModel, map_eq_pure_bind, pure_bind, Sail.BitVec.castWidth_eq]
  by_cases hleft : (a == FPType_QNaN && b != FPType_QNaN) = true
  · simp only [hleft, ↓reduceIte]
  · by_cases hright : (a != FPType_QNaN && b == FPType_QNaN) = true <;>
      simp only [hleft, hright, Bool.false_eq_true, ↓reduceIte, pure_bind]

private theorem alternateControl_sail (fpcr : BitVec 64) : (alternateControl fpcr).sail = (do
    let gate ← HaveAltFP ()
    if gate then
      let a32 ← UsingAArch32 ()
      pure (!a32 && _get_FPCRType_AH fpcr == 1#1)
    else pure false : SailM Bool) := by
  unfold alternateControl
  rw [Effects.sail_bind_effect, Effects.sail_alternateFP]
  simp only [Effects.alternateModel, bind_assoc]
  congr 1
  funext gate
  cases gate <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, pure_bind, bind_assoc,
    Bool.false_and, pure_sail]

theorem value_sail (fmt : Format) (minimum numeric : Bool)
    (a b : BitVec fmt.bits) (fpcr : BitVec 64) :
    (value (real := real) fmt minimum numeric a b fpcr).sail =
      (if numeric then
        if minimum then FPMinNum (real := real) a b fpcr else FPMaxNum (real := real) a b fpcr
      else if minimum then FPMin (real := real) a b fpcr else FPMax (real := real) a b fpcr) := by
  have width : ((Sail.BitVec.length b == 16) ||
    ((Sail.BitVec.length b == 32) || (Sail.BitVec.length b == 64))) = true := by cases fmt <;> rfl
  cases minimum <;> cases numeric <;>
    simp only [value, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, Effects.sail_bind_effect,
      bumpAll_sail,
      unpack_sail, alternateControl_sail, base_sail, base_raw,
      numberSites, bumpModel, List.foldr_cons, List.foldr_nil, FPMin, FPMax, FPMinNum, FPMaxNum,
      width, ArmFull.assert, PreSail.assert, map_eq_pure_bind, Sail.BitVec.castWidth_eq, pure_sail,
      substitute_sail, discardType, pure_bind, bind_assoc, bind_pure, numericNaN,
        Sail.BitVec.length, Bool.false_and] <;>
    try rfl <;>
    funext s <;>
    simp only [Bind.bind, EStateM.bind, occLabel_run, undefined_FPType, PreSail.internal_pick_at,
      PreSail.undefined_nat_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, isNaN] <;>
    rfl


private def modelValue (fmt : Format) (minimum numeric : Bool)
    (a b : BitVec fmt.bits) (fpcr : BitVec 64) : SailM (BitVec fmt.bits) :=
  if numeric then
    if minimum then FPMinNum (real := real) a b fpcr else FPMaxNum (real := real) a b fpcr
  else if minimum then FPMin (real := real) a b fpcr else FPMax (real := real) a b fpcr

def program (fmt : Format) (minimum numeric : Bool) (d n m : Fin 32) : Prog :=
  calculation fmt d n (binaryOperands fmt n m) (fun args fpcr => value (real := real) fmt minimum
    numeric args.1 args.2 fpcr)

omit [SailReal.Laws real] in
private theorem model_shell (fmt : Format) (minimum numeric : Bool) (d n m : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    model (real := real) fmt minimum numeric d n m s =
      calculationModel fmt d n (binaryOperands fmt n m)
        (fun args fpcr => modelValue (real := real) fmt minimum numeric args.1 args.2 fpcr) s := by
  unfold model execute_aarch64_instrs_float_arithmetic_max_min calculationModel CheckFPEnabled64
  cases check : AArch64_CheckFPEnabled () s with
  | error e t => simp only [Bind.bind, EStateM.bind, check]
  | ok checked t =>
    cases checked
    simp only [map_eq_pure_bind, bind_assoc, pure_bind, bind_pure]
    have same := hSA.checkFPEnabled_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 check
    have tReady : ReadyBtiStep.ExecutionConfig t.regs := by rwa [same]
    simp only [Bind.bind, EStateM.bind, check, get, getThe, MonadStateOf.get, EStateM.get,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, fpcr_read_run, binaryOperands,
      readV_run n fmt.bits fmt.legal t, readV_run m fmt.bits fmt.legal t,
      Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, Zeros]
    let plan := mergePlan (fpcrAt t.regs) t.regs
    let mid := BtiStep.bumpsState plan.2 t
    have midSame : mid.regs = t.regs := bumpsState_regs _ _
    have merged : IsMerging (fpcrAt t.regs) t = .ok plan.1 mid := merging_run _ t tReady
    have read : V_read n.val 128 mid = .ok (SimdReg.readV n 128 mid.regs) mid :=
      readV_run n 128 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) mid
    cases choice : plan.1 <;>
      simp only [accumulateModel, Bind.bind, EStateM.bind, merged, choice, read, fpcr_read_run,
        midSame, Bool.false_eq_true, ↓reduceIte, Pure.pure, EStateM.pure, Zeros]
    all_goals
      have insert (seed : BitVec 128) (value : BitVec fmt.bits) (out : State) :
          Elem_set seed (0 : Int) fmt.bits value out = .ok (VectorLanes.insert seed 0 fmt.bits
            value) out :=
        insert_run seed 0 fmt.bits value
          (by simpa only [Nat.zero_add, Nat.one_mul] using fmt.fits) out
      cases minimum <;> cases numeric <;>
        simp only [operation, modelValue, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          Functor.map, EStateM.map, insert, Sail.BitVec.castWidth_eq]
    all_goals
      first
      | generalize hr : FPMax (SimdReg.readV n fmt.bits t.regs)
          (SimdReg.readV m fmt.bits t.regs) (fpcrAt t.regs) mid = out
        cases out <;> rfl
      | generalize hr : FPMaxNum (SimdReg.readV n fmt.bits t.regs)
          (SimdReg.readV m fmt.bits t.regs) (fpcrAt t.regs) mid = out
        cases out <;> rfl
      | generalize hr : FPMin (SimdReg.readV n fmt.bits t.regs)
          (SimdReg.readV m fmt.bits t.regs) (fpcrAt t.regs) mid = out
        cases out <;> rfl
      | generalize hr : FPMinNum (SimdReg.readV n fmt.bits t.regs)
          (SimdReg.readV m fmt.bits t.regs) (fpcrAt t.regs) mid = out
        cases out <;> rfl

theorem program_run (fmt : Format) (minimum numeric : Bool) (d n m : Fin 32) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) :
    model (real := real) fmt minimum numeric d n m s =
      (program (real := real) fmt minimum numeric d n m).run s := by
  rw [model_shell fmt minimum numeric d n m s cfg, program,
    calculation_run fmt d n _ _ s cfg]
  simp only [value_sail, modelValue]
def minmaxBody (bti : Bool) (bump : Nat) (ftype : BitVec 2) (body : Format → Prog) : Prog :=
  let valid (fmt : Format) : Prog := BtiStep.bumps [bump] (EodCases.eodW bti (body fmt))
  match Format.select ftype with
  | none => eodInvalid bti
  | some .half => testRegs (fun r => featureAt r .FEAT_FP16) (valid .half) (eodInvalid bti)
  | some .single => valid .single
  | some .double => valid .double

theorem step_fmax
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fmax_float_aarch64_instrs_float_arithmetic_max_min s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fmax_float_aarch64_instrs_float_arithmetic_max_min.mask =
      Form.fmax_float_aarch64_instrs_float_arithmetic_max_min.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.fmax_float_aarch64_instrs_float_arithmetic_max_min.seeIndex r) [.bInt .SEE]
        (minmaxBody bti 4262 ftype (fun fmt => program (real := real) fmt false false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨11, by change 11 < 37; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E204800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 349 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 2 = 0#2 := sliceOfMask (lo := 12) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fmax_float_aarch64_instrs_float_arithmetic_max_min (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 2) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed12, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 349 s.regs }
  change decode_fmax_float_aarch64_instrs_float_arithmetic_max_min (real :=
    real) rd rn 0#2 rm ftype t =
    (minmaxBody bti 4262 ftype (fun fmt => program (real := real) fmt false false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 349 []
  have validRun (fmt : Format) :
      (BtiStep.bumps [4262] (EodCases.eodW bti (program (real := real) fmt false false
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => model (real := real) fmt false false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
        (BtiStep.bumpsState [4262] t) := by
    rw [bumps_run]
    let u := BtiStep.bumpsState [4262] t
    have hu : u.regs = t.regs := bumpsState_regs _ _
    have cu : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
    exact (hEod.eod_bind bti _ _ u (by rwa [hu]) cu.aarch64 cu.aa64el0
      (program_run fmt false false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ u cu)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [minmaxBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fmax_float_aarch64_instrs_float_arithmetic_max_min
    simp (config := { decide := true }) only [model, operation, Format.bits, nat, HaveFP16Ext,
      feature_run, hp16, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, bumpState,
      bind, EStateM.bind, PreSail.occLabel, undefined_FPMaxMinOp, PreSail.internal_pick_at,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fmaxnm
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fmaxnm_float_aarch64_instrs_float_arithmetic_max_min s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fmaxnm_float_aarch64_instrs_float_arithmetic_max_min.mask =
      Form.fmaxnm_float_aarch64_instrs_float_arithmetic_max_min.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.fmaxnm_float_aarch64_instrs_float_arithmetic_max_min.seeIndex r) [.bInt .SEE]
        (minmaxBody bti 4263 ftype (fun fmt => program (real := real) fmt false true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨12, by change 12 < 37; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E206800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 350 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 2 = 2#2 := sliceOfMask (lo := 12) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fmaxnm_float_aarch64_instrs_float_arithmetic_max_min (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 2) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed12, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 350 s.regs }
  change decode_fmaxnm_float_aarch64_instrs_float_arithmetic_max_min (real :=
    real) rd rn 2#2 rm ftype t =
    (minmaxBody bti 4263 ftype (fun fmt => program (real := real) fmt false true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 350 []
  have validRun (fmt : Format) :
      (BtiStep.bumps [4263] (EodCases.eodW bti (program (real := real) fmt false true
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => model (real := real) fmt false true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
        (BtiStep.bumpsState [4263] t) := by
    rw [bumps_run]
    let u := BtiStep.bumpsState [4263] t
    have hu : u.regs = t.regs := bumpsState_regs _ _
    have cu : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
    exact (hEod.eod_bind bti _ _ u (by rwa [hu]) cu.aarch64 cu.aa64el0
      (program_run fmt false true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ u cu)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [minmaxBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fmaxnm_float_aarch64_instrs_float_arithmetic_max_min
    simp (config := { decide := true }) only [model, operation, Format.bits, nat, HaveFP16Ext,
      feature_run, hp16, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, bumpState,
      bind, EStateM.bind, PreSail.occLabel, undefined_FPMaxMinOp, PreSail.internal_pick_at,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fmin
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fmin_float_aarch64_instrs_float_arithmetic_max_min s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fmin_float_aarch64_instrs_float_arithmetic_max_min.mask =
      Form.fmin_float_aarch64_instrs_float_arithmetic_max_min.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.fmin_float_aarch64_instrs_float_arithmetic_max_min.seeIndex r) [.bInt .SEE]
        (minmaxBody bti 4264 ftype (fun fmt => program (real := real) fmt true false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨13, by change 13 < 37; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E205800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 351 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 2 = 1#2 := sliceOfMask (lo := 12) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fmin_float_aarch64_instrs_float_arithmetic_max_min (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 2) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed12, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 351 s.regs }
  change decode_fmin_float_aarch64_instrs_float_arithmetic_max_min (real :=
    real) rd rn 1#2 rm ftype t =
    (minmaxBody bti 4264 ftype (fun fmt => program (real := real) fmt true false
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 351 []
  have validRun (fmt : Format) :
      (BtiStep.bumps [4264] (EodCases.eodW bti (program (real := real) fmt true false
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => model (real := real) fmt true false
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
        (BtiStep.bumpsState [4264] t) := by
    rw [bumps_run]
    let u := BtiStep.bumpsState [4264] t
    have hu : u.regs = t.regs := bumpsState_regs _ _
    have cu : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
    exact (hEod.eod_bind bti _ _ u (by rwa [hu]) cu.aarch64 cu.aa64el0
      (program_run fmt true false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ u cu)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [minmaxBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fmin_float_aarch64_instrs_float_arithmetic_max_min
    simp (config := { decide := true }) only [model, operation, Format.bits, nat, HaveFP16Ext,
      feature_run, hp16, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, bumpState,
      bind, EStateM.bind, PreSail.occLabel, undefined_FPMaxMinOp, PreSail.internal_pick_at,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

theorem step_fminnm
    [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    (real : Type) [SailReal real] [SailReal.Laws real] (bti : Bool) (pc : Int) (word : BitVec 32)
    (ftype : BitVec 2) (rm rn rd : BitVec 5) (s : State)
    (ready : UserReady Form.fminnm_float_aarch64_instrs_float_arithmetic_max_min s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.fminnm_float_aarch64_instrs_float_arithmetic_max_min.mask =
      Form.fminnm_float_aarch64_instrs_float_arithmetic_max_min.value)
    (hft : fld word 22 2 = ftype) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs
        (fun _ r => Register.SEE.set
        Form.fminnm_float_aarch64_instrs_float_arithmetic_max_min.seeIndex r) [.bInt .SEE]
        (minmaxBody bti 4265 ftype (fun fmt => program (real := real) fmt true true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 5 < segs.length := by change 5 < 16; decide
  let arm := segs[5].get ⟨14, by change 14 < 37; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x1E207800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 5 hseg none 352 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  have fixed12 : fld word 12 2 = 3#2 := sliceOfMask (lo := 12) (len := 2) hp (by decide)
  rw [hroute]
  change decode_fminnm_float_aarch64_instrs_float_arithmetic_max_min (real := real)
    (fld word 0 5) (fld word 5 5) (fld word 12 2) (fld word 16 5) (fld word 22 2) _ = _
  rw [hrd, hrn, fixed12, hrm, hft]
  let t : State := { s with regs := Register.SEE.set 352 s.regs }
  change decode_fminnm_float_aarch64_instrs_float_arithmetic_max_min (real :=
    real) rd rn 3#2 rm ftype t =
    (minmaxBody bti 4265 ftype (fun fmt => program (real := real) fmt true true
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)).run t
  have hb : featureAt t.regs .FEAT_BTI = bti := hbti
  have cfg : ReadyBtiStep.ExecutionConfig t.regs := hRdy.preparedConfig ready 352 []
  have validRun (fmt : Format) :
      (BtiStep.bumps [4265] (EodCases.eodW bti (program (real := real) fmt true true
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))).run t =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => model (real := real) fmt true true
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
        (BtiStep.bumpsState [4265] t) := by
    rw [bumps_run]
    let u := BtiStep.bumpsState [4265] t
    have hu : u.regs = t.regs := bumpsState_regs _ _
    have cu : ReadyBtiStep.ExecutionConfig u.regs := by rwa [hu]
    exact (hEod.eod_bind bti _ _ u (by rwa [hu]) cu.aarch64 cu.aa64el0
      (program_run fmt true true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩ u cu)).symm
  have invRun := eodInvalid_run bti t hb cfg
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases format_cases ftype with rfl | rfl | rfl | rfl
  all_goals
    cases hp16 : featureAt t.regs .FEAT_FP16 <;>
      simp (config := { decide := true }) only [minmaxBody, Format.select, testRegs_run,
        hp16, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow, Bool.false_eq_true, ↓reduceIte]
  all_goals
    first | rw [validRun] | rw [invRun]
  all_goals
    unfold decode_fminnm_float_aarch64_instrs_float_arithmetic_max_min
    simp (config := { decide := true }) only [model, operation, Format.bits, nat, HaveFP16Ext,
      feature_run, hp16, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl, bumpState,
      bind, EStateM.bind, PreSail.occLabel, undefined_FPMaxMinOp, PreSail.internal_pick_at,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, get, getThe,
      MonadStateOf.get, EStateM.get]
    first | rfl | cases __ArmCertEndOfDecode () t <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.ScalarFpMinMax
