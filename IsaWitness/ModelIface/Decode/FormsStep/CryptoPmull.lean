/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-! # `FormsStep` for `Crypto` PMULL (1 form: PMULL; D1005) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.CryptoKit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoPmull

abbrev Acc (esize : Nat) := BitVec esize × BitVec esize × BitVec 128

inductive ElementWidth where
  | byte
  | doubleword

def ElementWidth.bits : ElementWidth → Nat
  | .byte => 8
  | .doubleword => 64

def ElementWidth.lanes : ElementWidth → Nat
  | .byte => 8
  | .doubleword => 1

theorem ElementWidth.lanes_bits (w : ElementWidth) : w.lanes * w.bits = 64 := by
  cases w <;> rfl

def product (esize : Nat) (a b : BitVec esize) :
    BitVec (Sail.Int.toNatChecked (2 * (esize : Int))) :=
  Sail.BitVec.castWidth (PolynomialMult a b)

def productStep (esize : Nat) (a b : BitVec 64) (i : Nat) (r : BitVec 128) : Acc esize :=
  let x := element a i esize
  let y := element b i esize
  (x, y, insert r i (Sail.Int.toNatChecked (2 * (esize : Int))) (product esize x y))

private def modelStep (esize : Nat) (operand1 operand2 : BitVec 64)
    (e : Int) (acc : Acc esize) : SailM (ForInStep (Acc esize)) := do
  let (_, _, result) := acc
  let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand1 e esize))) :
    SailM (BitVec esize))
  let element1 := (w__0 : BitVec esize)
  let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand2 e esize))) :
    SailM (BitVec esize))
  let element2 := (w__1 : BitVec esize)
  let w__2 ← ((do
    (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
      (Sail.BitVec.castWidth (PolynomialMult element1 element2)))) : SailM (BitVec 128))
  let result := (w__2 : BitVec 128)
  pure (.yield (element1, element2, result))

private theorem modelStep_run (w : ElementWidth) (a b : BitVec 64) (i : Nat) (hi : i < w.lanes)
    (acc : Acc w.bits) (s : State) :
    modelStep w.bits a b i acc s = .ok (.yield (productStep w.bits a b i acc.2.2)) s := by
  have h := Nat.mul_le_mul_right w.bits (show i + 1 ≤ w.lanes by omega)
  rw [w.lanes_bits] at h
  have resultBound : (i + 1) * Sail.Int.toNatChecked (2 * (w.bits : Int)) ≤ 128 := by
    cases w <;> simp [ElementWidth.bits, ElementWidth.lanes] at hi ⊢ <;> omega
  obtain ⟨_, _, r⟩ := acc
  simp only [modelStep, productStep, product, bind, EStateM.bind, pure, EStateM.pure,
    Functor.map, EStateM.map, element_run a i w.bits h, element_run b i w.bits h,
    Sail.BitVec.castWidth_eq, insert_run r i _ _ resultBound]

def modelLoop (esize : Nat) (elements : Int) (operand1 operand2 : BitVec 64)
    (element1 element2 : BitVec esize) (result : BitVec 128) : SailM (Acc esize) :=
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand1 e esize))) :
            SailM (BitVec esize))
          let element1 := (w__0 : BitVec esize)
          let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand2 e esize))) :
            SailM (BitVec esize))
          let element2 := (w__1 : BitVec esize)
          let w__2 ← ((do
            (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
              (Sail.BitVec.castWidth (PolynomialMult element1 element2)))) : SailM (BitVec 128))
          let result := (w__2 : BitVec 128)
          (pure ((element1, element2, result)))
      (pure loop_vars))) : SailM ((BitVec esize) × (BitVec esize) × (BitVec 128)))

private theorem modelLoop_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (w : ElementWidth) (a b : BitVec 64) (x y : BitVec w.bits)
    (seed : BitVec 128) (s : State) :
    modelLoop w.bits w.lanes a b x y seed s = .ok
      ((List.range' 0 w.lanes).foldl
        (fun (acc : Acc w.bits) i => productStep w.bits a b i acc.2.2) (x, y, seed)) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds w.lanes) (x, y, seed) (modelStep w.bits a b))
    (fun v => pure v) s = _
  simp only [EStateM.bind,
    rangeFold_run _ _ _ _ _ (fun i hi acc => modelStep_run w a b i hi acc s),
    pure, EStateM.pure]

private theorem loop_value (w : ElementWidth) (a b : BitVec 64) (x y : BitVec w.bits)
    (seed : BitVec 128) (lanes : List Nat) :
    (lanes.foldl (fun (acc : Acc w.bits) i => productStep w.bits a b i acc.2.2)
      (x, y, seed)).2.2 =
      lanes.foldl (fun v i => (productStep w.bits a b i v).2.2) seed := by
  induction lanes generalizing x y seed with
  | nil => rfl
  | cons lane rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨x', y', r'⟩ := productStep w.bits a b lane seed
    exact ih x' y' r'

private theorem getWrite {size : Nat} (r : BitVec 128) (lo : Nat) (val : BitVec size)
    (i : Nat) (hi : i < 128) :
    (Sail.BitVec.updateSubrange' r lo size val).getLsbD i =
      if lo ≤ i ∧ i < lo + size then val.getLsbD (i - lo) else r.getLsbD i := by
  simp only [Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h0 : i < lo
  · have hn : ¬ lo ≤ i := by omega
    simp [h0, hn]
  by_cases h1 : i < lo + size
  · have h2 : lo ≤ i := by omega
    have h3 : i - lo < size := by omega
    have h4 : i - lo < 128 := by omega
    simp [h0, h1, h2, h3, h4]
  · have h2 : ¬ i - lo < size := by omega
    have hb : val.getLsbD (i - lo) = false := by
      rw [BitVec.getLsbD_eq_getMsbD]
      simp [h2]
    simp [h0, h1, h2, hb]

private def put {size : Nat} (fill : Nat → BitVec size) (r : BitVec 128) (j : Nat) :
    BitVec 128 :=
  Sail.BitVec.updateSubrange' r (j * size) size (fill j)

private theorem fold_agrees {size : Nat} (fill : Nat → BitVec size) (lanes : List Nat)
    (u v : BitVec 128) (i : Nat) (hi : i < 128) (agree : u.getLsbD i = v.getLsbD i) :
    (lanes.foldl (put fill) u).getLsbD i = (lanes.foldl (put fill) v).getLsbD i := by
  induction lanes generalizing u v with
  | nil => exact agree
  | cons j rest ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [put, getWrite _ _ _ _ hi]
    rw [agree]

private theorem fold_covers {size : Nat} (fill : Nat → BitVec size) (lanes : List Nat)
    (u v : BitVec 128) (i : Nat) (hi : i < 128)
    (cover : ∃ j ∈ lanes, j * size ≤ i ∧ i < j * size + size) :
    (lanes.foldl (put fill) u).getLsbD i = (lanes.foldl (put fill) v).getLsbD i := by
  induction lanes generalizing u v with
  | nil => simp at cover
  | cons j rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨k, hk, covered⟩ := cover
    rcases List.mem_cons.mp hk with found | tail
    · subst k
      apply fold_agrees fill rest _ _ _ hi
      simp only [put, getWrite _ _ _ _ hi, ite_eq_left covered]
    · exact ih _ _ ⟨k, tail, covered⟩

private theorem fill_bytes (fill : Nat → BitVec 16) (u v : BitVec 128) :
    (List.range' 0 8).foldl (put fill) u = (List.range' 0 8).foldl (put fill) v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  apply fold_covers fill _ _ _ _ hbit
  refine ⟨bit / 16, ?_, by omega, by omega⟩
  rw [List.mem_range']
  exact ⟨bit / 16, by omega, by omega⟩

private theorem fill_whole (fill : Nat → BitVec 128) (u v : BitVec 128) :
    (List.range' 0 1).foldl (put fill) u = (List.range' 0 1).foldl (put fill) v := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  apply fold_covers fill _ _ _ _ hbit
  exact ⟨0, by decide, by simp, by simpa using hbit⟩

def math (w : ElementWidth) (a b : BitVec 64) : BitVec 128 :=
  (List.range' 0 w.lanes).foldl (fun v i => (productStep w.bits a b i v).2.2) 0

private theorem math_from (w : ElementWidth) (a b : BitVec 64) (seed : BitVec 128) :
    (List.range' 0 w.lanes).foldl (fun v i => (productStep w.bits a b i v).2.2) seed =
      math w a b := by
  cases w with
  | byte =>
    let fill (i : Nat) : BitVec 16 := product 8 (element a i 8) (element b i 8)
    exact fill_bytes fill seed 0
  | doubleword =>
    let fill (i : Nat) : BitVec 128 := product 64 (element a i 64) (element b i 64)
    exact fill_whole fill seed 0

def half (r : Regs) (reg : Fin 32) (high : Bool) : BitVec 64 :=
  if high then Sail.BitVec.extractLsb (readV reg 128 r) 127 64 else readV reg 64 r

private theorem half_run (reg : Fin 32) (high : Bool) (s : State) :
    Vpart_read reg.val high.toNat 64 s = .ok (half s.regs reg high) s := by
  have hreg : (reg.val : Int) ≤ 31 := by omega
  have h0 : 0 ≤ (reg.val : Int) := by omega
  cases high <;>
    simp [Vpart_read, half, Bool.toNat, bind, EStateM.bind, pure, EStateM.pure,
      ArmFull.assert, PreSail.assert, Functor.map, EStateM.map, hreg, h0,
      readV_run reg 64 (by simp [Width]), readV_run reg 128 (by simp [Width]),
      Sail.BitVec.castWidth_eq, Sail.Int.toNatChecked, Int.toNatChecked]

def pmullValue (w : ElementWidth) (high : Bool) (n m : Fin 32) (r : Regs) : BitVec 128 :=
  math w (half r n high) (half r m high)

def pmullSites : List Nat := [4675, 4676, 4677]

def pmullModel (w : ElementWidth) (high : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly
    d.val 64 w.lanes w.bits m.val n.val high.toNat

private def modelPhases (w : ElementWidth) (high : Bool) (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth <$> Vpart_read n.val high.toNat 64
  let b ← Sail.BitVec.castWidth <$> Vpart_read m.val high.toNat 64
  let seed ← ((do (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← occLabel 4675) 128))) :
    SailM (BitVec 128))
  let x ← ((do (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← occLabel 4676)
    (Sail.Int.toNatChecked (w.bits : Int))))) : SailM (BitVec w.bits))
  let y ← ((do (Sail.BitVec.castWidth <$> (undefined_bitvector_at (← occLabel 4677)
    (Sail.Int.toNatChecked (w.bits : Int))))) : SailM (BitVec w.bits))
  let out ← modelLoop w.bits w.lanes a b x y seed
  V_set d.val (Sail.Int.toNatChecked (2 * (64 : Int))) (Sail.BitVec.castWidth out.2.2)

private theorem store_width (d : Fin 32) (x : BitVec 128) (s : State) :
    V_set d.val (Sail.Int.toNatChecked (2 * (64 : Int))) (Sail.BitVec.castWidth x) s =
      V_set d.val 128 x s := rfl

private theorem pmull_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (w : ElementWidth) (high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (pmullModel w high d n m) pmullSites d (pmullValue w high n m) := by
  change VectorResult.ResultEquation (modelPhases w high d n m) pmullSites d
    (pmullValue w high n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp only [modelPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ u =>
    simp only [modelPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, half_run,
      Functor.map, EStateM.map, Sail.BitVec.castWidth_eq, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, pure, EStateM.pure, modelLoop_run, loop_value, math_from, pmullSites,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, pmullValue, store_width]

private theorem size_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  have opts : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases opts with h | h | h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))

private theorem high_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have opts : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases opts with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)

def pmullWidth (size : BitVec 2) : ElementWidth :=
  if size == 0#2 then .byte else .doubleword

def pmullProg (size : BitVec 2) (q : BitVec 1) (rd rn rm : BitVec 5) : Prog :=
  let d : Fin 32 := ⟨rd.toNat, rd.isLt⟩
  let n : Fin 32 := ⟨rn.toNat, rn.isLt⟩
  let m : Fin 32 := ⟨rm.toNat, rm.isLt⟩
  if size == 0#2 then VectorResult.prog pmullSites d (pmullValue .byte (q == 1#1) n m)
  else if size == 3#2 then
    .test (fun st => featureAt st.regs .FEAT_PMULL)
      (VectorResult.prog pmullSites d (pmullValue .doubleword (q == 1#1) n m))
      (.raise (fun _ => .Error_Undefined ()))
  else .raise (fun _ => .Error_Undefined ())

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

theorem step_pmull {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly =
      Form.value
        Form.pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly)
    (hq : fld word 30 1 = q) (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (pmullProg size q rd rn rm)))).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 8 < segs.length := by change 8 < 16; decide
  let arm := segs[8].get ⟨35, by change 35 < 42; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 8 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases size_cases size with rfl | rfl | rfl | rfl
  · simp only [pmullProg, BitVec.reduceBEq, ↓reduceIte]
    refine vectorResultStep ready hbti (by simp [Width]) ?_
      (pmull_run .byte (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
    rw [hroute]
    change decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly
      (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
    rw [hrd, hrn, hrm, hsize, hq]
    rcases high_cases q with rfl | rfl <;>
      simp (config := { decide := true }) only [
        decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
        pmullModel, ElementWidth.bits, ElementWidth.lanes, Bool.toNat, BitVec.reduceBEq,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
        nat, BtiStep.bumpsState, List.foldl_nil] <;> rfl
  · simp only [pmullProg, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine eodStep ready hbti ?_ rfl
    rw [hroute]
    change decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly
      (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
    rw [hrd, hrn, hrm, hsize, hq]
    simp (config := { decide := true }) [
      decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
      bind, EStateM.bind, BtiStep.bumpsState]; rfl
  · simp only [pmullProg, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine eodStep ready hbti ?_ rfl
    rw [hroute]
    change decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly
      (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
    rw [hrd, hrn, hrm, hsize, hq]
    simp (config := { decide := true }) [
      decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
      bind, EStateM.bind, BtiStep.bumpsState]; rfl
  · simp only [pmullProg, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
      (pmull_run .doubleword (q == 1#1) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
        ⟨rm.toNat, rm.isLt⟩)
    all_goals
      intro hf
      rw [hroute]
      change decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly
        (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _
      rw [hrd, hrn, hrm, hsize, hq]
      rcases high_cases q with rfl | rfl <;>
        simp (config := { decide := true }) only [
          decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly,
          HaveBit128PMULLExt, feature_run, featureAt_see, hf, pmullModel, ElementWidth.bits,
          ElementWidth.lanes, Bool.toNat, BitVec.reduceBEq, Bool.false_or, Bool.not_true,
          Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
          nat, BtiStep.bumpsState, List.foldl_nil] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoPmull
