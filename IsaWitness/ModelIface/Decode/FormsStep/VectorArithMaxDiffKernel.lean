/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` extrema & absolute difference (D934 / D937)

Proves `maxMinSingleModel_run`, `maxMinPairModel_run`, and `absDiffModel_run` once for all
12 forms (`Smax`, `Smin`, `Umax`, `Umin`, `Smaxp`, `Sminp`, `Umaxp`, `Uminp`, `Saba`, `Sabd`,
`Uaba`, `Uabd`).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel

def wideningLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  if size == 3#2 then none else Layout.fromEncoding size wide

private theorem fold_project {α β γ : Type} (xs : List γ) (proj : α → β)
    (stepA : α → γ → α) (stepB : β → γ → β)
    (comm : ∀ a x, proj (stepA a x) = stepB (proj a) x) (init : α) :
    proj (xs.foldl stepA init) = xs.foldl stepB (proj init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, comm]

private theorem extendedLane_run {n : Nat} (pos : 0 < n) (isUnsigned : Bool) (x : BitVec n)
    (s : State) :
    asl_Int x isUnsigned s = .ok (extendedLane isUnsigned x) s := by
  cases isUnsigned <;>
    simp [asl_Int, extendedLane, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
      PreSail.assert, Sail.BitVec.length, pos] <;> rfl

/-! ## 1. `max_min_single` (`Smax`, `Smin`, `Umax`, `Umin`; 4 forms) -/

def extremaMath (minimum : Bool) (x y : Int) : Int :=
  if minimum then min x y else max x y

def extremaLane {w : Nat} (l : Shape w) (minimum isUnsigned : Bool) (a b : BitVec w) (i : Nat) :
    BitVec l.bits :=
  lowBits l.bits (extremaMath minimum
    (extendedLane isUnsigned (VectorLanes.element a i l.bits))
    (extendedLane isUnsigned (VectorLanes.element b i l.bits)))

def extremaValue {w : Nat} (l : Shape w) (minimum isUnsigned : Bool) (n m : Fin 32) (r : Regs) :
    BitVec w :=
  l.packed (extremaLane l minimum isUnsigned (SimdReg.readV n w r) (SimdReg.readV m w r))

def maxMinSingleModel {w : Nat} (l : Shape w) (minimum isUnsigned : Bool) (d n m : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
    d.val w l.lanes l.bits m.val minimum n.val isUnsigned

private abbrev MaxMinAcc (datasize : Nat) := Int × Int × Int × BitVec datasize

private noncomputable def maxMinSingleBody {esize datasize : Nat} (minimum isUnsigned : Bool)
    (a b : BitVec datasize) (e : Int) (acc : MaxMinAcc datasize) :
    SailM (ForInStep (MaxMinAcc datasize)) := do
  let (element1, element2, maxmin, result) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
    let element1 : Int := (w__1 : Int)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
    let element2 : Int := (w__3 : Int)
    let maxmin : Int :=
      if (minimum : Bool) then (Min.min element1 element2) else (Max.max element1 element2)
    let w__4 ← ((do (Elem_set result e esize
      (Sail.BitVec.castWidth (integer_subrange maxmin (esize -i 1) 0)))) :
        SailM (BitVec datasize))
    let result := (w__4 : BitVec datasize)
    pure (element1, element2, maxmin, result)
  pure (.yield next)

private def maxMinSingleStep {w : Nat} (l : Shape w) (minimum isUnsigned : Bool) (a b : BitVec w)
    (i : Nat) (st : MaxMinAcc w) : MaxMinAcc w :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  let mm := extremaMath minimum x y
  (x, y, mm, VectorLanes.insert st.2.2.2 i l.bits (extremaLane l minimum isUnsigned a b i))

private theorem maxMinSingleBody_run {w : Nat} (l : Shape w) (minimum isUnsigned : Bool)
    (a b : BitVec w) (i : Nat) (hi : i < l.lanes) (st : MaxMinAcc w) (s : State) :
    maxMinSingleBody (esize := l.bits) minimum isUnsigned a b i st s =
      .ok (.yield (maxMinSingleStep l minimum isUnsigned a b i st)) s := by
  have inside := l.inBounds i hi
  simp only [maxMinSingleBody, maxMinSingleStep, extremaLane, extremaMath, lowBits,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run a i l.bits inside,
    element_run b i l.bits inside, extendedLane_run l.width_pos,
    insert_run st.2.2.2 i l.bits _ inside, Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def maxMinSingleLoop {esize datasize : Nat} (elements : Int)
    (minimum isUnsigned : Bool) (a b : BitVec datasize) (initial : MaxMinAcc datasize) :
    SailM (MaxMinAcc datasize) :=
  let (element1, element2, maxmin, result) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, maxmin, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, maxmin, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) :
            SailM (BitVec esize))
          let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
          let element1 : Int := (w__1 : Int)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
          let element2 : Int := (w__3 : Int)
          let maxmin : Int :=
            if (minimum : Bool) then (Min.min element1 element2) else (Max.max element1 element2)
          let w__4 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (integer_subrange maxmin (esize -i 1) 0)))) :
              SailM (BitVec datasize))
          let result := (w__4 : BitVec datasize)
          pure (element1, element2, maxmin, result)
      pure loop_vars)) : SailM (Int × Int × Int × BitVec datasize))

private noncomputable def maxMinSingleWrite {w : Nat} (l : Shape w) (minimum isUnsigned : Bool)
    (d : Fin 32) (a b : BitVec w) (initial : MaxMinAcc w) : SailM Unit := do
  let final ← maxMinSingleLoop (esize := l.bits) l.lanes minimum isUnsigned a b initial
  V_set d.val w (Sail.BitVec.castWidth final.2.2.2)

private theorem maxMinSingleWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (minimum isUnsigned : Bool) (d : Fin 32) (a b : BitVec w)
    (e1 e2 mm : Int) (seed : BitVec w) (s : State) :
    maxMinSingleWrite l minimum isUnsigned d a b (e1, e2, mm, seed) s =
      V_set d.val w (l.packed (extremaLane l minimum isUnsigned a b)) s := by
  have loop : maxMinSingleLoop (esize := l.bits) l.lanes minimum isUnsigned a b (e1, e2, mm, seed) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, mm, seed)
        (maxMinSingleBody (esize := l.bits) minimum isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (maxMinSingleBody (esize := l.bits) minimum isUnsigned a b)
    (maxMinSingleStep l minimum isUnsigned a b) (e1, e2, mm, seed) s
    (fun i hi st => maxMinSingleBody_run l minimum isUnsigned a b i hi st s)
  unfold maxMinSingleWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : MaxMinAcc w) => a.2.2.2)
    (fun st i => maxMinSingleStep l minimum isUnsigned a b i st)
    (fun r i => VectorLanes.insert r i l.bits (extremaLane l minimum isUnsigned a b i))
    (by intros; rfl) (e1, e2, mm, seed)
  rw [proj, shape_fold_packed]

private noncomputable def maxMinSinglePhases {w : Nat} (l : Shape w) (minimum isUnsigned : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val w))) : SailM (BitVec w))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4821)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4822) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4823) ())) : SailM Int)
  let mm ← ((do (undefined_int_at (← PreSail.occLabel 4824) ())) : SailM Int)
  maxMinSingleWrite l minimum isUnsigned d a b (e1, e2, mm, result)

theorem maxMinSingleModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (minimum isUnsigned : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (maxMinSingleModel l minimum isUnsigned d n m)
      [4821, 4822, 4823, 4824] d (extremaValue l minimum isUnsigned n m) := by
  change VectorResult.ResultEquation (maxMinSinglePhases l minimum isUnsigned d n m)
    [4821, 4822, 4823, 4824] d (extremaValue l minimum isUnsigned n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [maxMinSinglePhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [maxMinSinglePhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n w l.legal, readV_run m w l.legal, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      maxMinSingleWrite_run, extremaValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

/-! ## 2. `max_min_pair` (`Smaxp`, `Sminp`, `Umaxp`, `Uminp`; 4 forms) -/

def pairConcat {w : Nat} (a b : BitVec w) : BitVec (2 * w) :=
  Sail.BitVec.castWidth (b +++ a)

def pairLane {wide : Bool} (l : Layout wide) (minimum isUnsigned : Bool)
    (input : BitVec (2 * dataSize wide)) (i : Nat) : BitVec l.bits :=
  let a := extendedLane isUnsigned (VectorLanes.element input (2 * i) l.bits)
  let b := extendedLane isUnsigned (VectorLanes.element input (2 * i + 1) l.bits)
  lowBits l.bits (if minimum then min a b else max a b)

def pairValue {wide : Bool} (l : Layout wide) (minimum isUnsigned : Bool) (n m : Fin 32)
    (r : Regs) : BitVec (dataSize wide) :=
  packed l (pairLane l minimum isUnsigned
    (pairConcat (SimdReg.readV n (dataSize wide) r) (SimdReg.readV m (dataSize wide) r)))

def maxMinPairModel {wide : Bool} (l : Layout wide) (minimum isUnsigned : Bool) (d n m : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
    d.val (dataSize wide) l.lanes l.bits m.val minimum n.val isUnsigned

private theorem pairInBoundsEven {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.lanes) :
    (2 * i + 1) * l.bits ≤ 2 * dataSize wide := by
  have h := l.srcBound i hi
  have h1 : (2 * i + 1) * l.bits ≤ 2 * ((i + 1) * l.bits) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  omega

private theorem pairInBoundsOdd {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.lanes) :
    (2 * i + 1 + 1) * l.bits ≤ 2 * dataSize wide := by
  have h := l.srcBound i hi
  have h1 : (2 * i + 1 + 1) * l.bits = 2 * ((i + 1) * l.bits) := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
  omega

private noncomputable def maxMinPairBody {esize datasize : Nat} (minimum isUnsigned : Bool)
    (concat : BitVec (2 * datasize)) (e : Int) (acc : MaxMinAcc datasize) :
    SailM (ForInStep (MaxMinAcc datasize)) := do
  let (element1, element2, maxmin, result) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read concat (2 *i e) esize))) :
      SailM (BitVec esize))
    let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
    let element1 : Int := (w__1 : Int)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read concat ((2 *i e) +i 1) esize))) :
      SailM (BitVec esize))
    let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
    let element2 : Int := (w__3 : Int)
    let maxmin : Int :=
      if (minimum : Bool) then (Min.min element1 element2) else (Max.max element1 element2)
    let w__4 ← ((do (Elem_set result e esize
      (Sail.BitVec.castWidth (integer_subrange maxmin (esize -i 1) 0)))) :
        SailM (BitVec datasize))
    let result := (w__4 : BitVec datasize)
    pure (element1, element2, maxmin, result)
  pure (.yield next)

private def maxMinPairStep {wide : Bool} (l : Layout wide) (minimum isUnsigned : Bool)
    (concat : BitVec (2 * dataSize wide)) (i : Nat) (st : MaxMinAcc (dataSize wide)) :
    MaxMinAcc (dataSize wide) :=
  let x := extendedLane isUnsigned (VectorLanes.element concat (2 * i) l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element concat (2 * i + 1) l.bits)
  let mm := if minimum then min x y else max x y
  (x, y, mm, VectorLanes.insert st.2.2.2 i l.bits (pairLane l minimum isUnsigned concat i))

private theorem maxMinPairBody_run {wide : Bool} (l : Layout wide) (minimum isUnsigned : Bool)
    (concat : BitVec (2 * dataSize wide)) (i : Nat) (hi : i < l.lanes)
    (st : MaxMinAcc (dataSize wide)) (s : State) :
    maxMinPairBody (esize := l.bits) minimum isUnsigned concat i st s =
      .ok (.yield (maxMinPairStep l minimum isUnsigned concat i st)) s := by
  have inside := (Shape.vector l).inBounds i hi
  have evenB := pairInBoundsEven l i hi
  have oddB := pairInBoundsOdd l i hi
  have h2 : (2 : Int) *i (i : Int) = ((2 * i : Nat) : Int) := by
    change (2 : Int) * (i : Int) = _; omega
  have h2p1 : ((2 * i : Nat) : Int) +i (1 : Int) = ((2 * i + 1 : Nat) : Int) := by
    change ((2 * i : Nat) : Int) + 1 = _; omega
  simp only [maxMinPairBody, maxMinPairStep, pairLane, lowBits, h2, h2p1,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run concat (2 * i) l.bits evenB,
    element_run concat (2 * i + 1) l.bits oddB, extendedLane_run l.width_pos,
    insert_run st.2.2.2 i l.bits _ inside, Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def maxMinPairLoop {esize datasize : Nat} (elements : Int)
    (minimum isUnsigned : Bool) (concat : BitVec (2 * datasize)) (initial : MaxMinAcc datasize) :
    SailM (MaxMinAcc datasize) :=
  let (element1, element2, maxmin, result) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, maxmin, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, maxmin, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read concat (2 *i e) esize))) :
            SailM (BitVec esize))
          let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
          let element1 : Int := (w__1 : Int)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read concat ((2 *i e) +i 1) esize))) :
            SailM (BitVec esize))
          let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
          let element2 : Int := (w__3 : Int)
          let maxmin : Int :=
            if (minimum : Bool) then (Min.min element1 element2) else (Max.max element1 element2)
          let w__4 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (integer_subrange maxmin (esize -i 1) 0)))) :
              SailM (BitVec datasize))
          let result := (w__4 : BitVec datasize)
          pure (element1, element2, maxmin, result)
      pure loop_vars)) : SailM (Int × Int × Int × BitVec datasize))

private noncomputable def maxMinPairWrite {wide : Bool} (l : Layout wide)
    (minimum isUnsigned : Bool) (d : Fin 32) (concat : BitVec (2 * dataSize wide))
    (initial : MaxMinAcc (dataSize wide)) : SailM Unit := do
  let final ← maxMinPairLoop (esize := l.bits) l.lanes minimum isUnsigned concat initial
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth final.2.2.2)

private theorem maxMinPairWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (l : Layout wide) (minimum isUnsigned : Bool) (d : Fin 32)
    (concat : BitVec (2 * dataSize wide)) (e1 e2 mm : Int) (seed : BitVec (dataSize wide))
    (s : State) :
    maxMinPairWrite l minimum isUnsigned d concat (e1, e2, mm, seed) s =
      V_set d.val (dataSize wide) (packed l (pairLane l minimum isUnsigned concat)) s := by
  have loop : maxMinPairLoop (esize := l.bits) l.lanes minimum isUnsigned concat (e1, e2, mm, seed)
      = EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, mm, seed)
          (maxMinPairBody (esize := l.bits) minimum isUnsigned concat)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (maxMinPairBody (esize := l.bits) minimum isUnsigned concat)
    (maxMinPairStep l minimum isUnsigned concat) (e1, e2, mm, seed) s
    (fun i hi st => maxMinPairBody_run l minimum isUnsigned concat i hi st s)
  unfold maxMinPairWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes)
    (fun (a : MaxMinAcc (dataSize wide)) => a.2.2.2)
    (fun st i => maxMinPairStep l minimum isUnsigned concat i st)
    (fun r i => VectorLanes.insert r i l.bits (pairLane l minimum isUnsigned concat i))
    (by intros; rfl) (e1, e2, mm, seed)
  rw [proj]
  exact congrArg (fun v => V_set d.val (dataSize wide) v s)
    (shape_fold_packed (Shape.vector l) (pairLane l minimum isUnsigned concat) seed)

private noncomputable def maxMinPairPhases {wide : Bool} (l : Layout wide)
    (minimum isUnsigned : Bool) (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val (dataSize wide)))) :
    SailM (BitVec (dataSize wide)))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val (dataSize wide)))) :
    SailM (BitVec (dataSize wide)))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4825)
    (Sail.Int.toNatChecked ((dataSize wide) : Int))))) : SailM (BitVec (dataSize wide)))
  let concat : BitVec (2 * dataSize wide) := Sail.BitVec.castWidth (b +++ a)
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4826) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4827) ())) : SailM Int)
  let mm ← ((do (undefined_int_at (← PreSail.occLabel 4828) ())) : SailM Int)
  maxMinPairWrite l minimum isUnsigned d concat (e1, e2, mm, result)

theorem maxMinPairModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {wide : Bool} (l : Layout wide) (minimum isUnsigned : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (maxMinPairModel l minimum isUnsigned d n m)
      [4825, 4826, 4827, 4828] d (pairValue l minimum isUnsigned n m) := by
  change VectorResult.ResultEquation (maxMinPairPhases l minimum isUnsigned d n m)
    [4825, 4826, 4827, 4828] d (pairValue l minimum isUnsigned n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [maxMinPairPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [maxMinPairPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n (dataSize wide) (Shape.vector l).legal,
      readV_run m (dataSize wide) (Shape.vector l).legal, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      maxMinPairWrite_run, pairValue, pairConcat, BtiStep.bumpsState, List.foldl_cons,
      List.foldl_nil]

/-! ## 3. `uniform_diff` (`Saba`, `Sabd`, `Uaba`, `Uabd`; 4 forms) -/

def absDiffDiff {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w) (i : Nat) :
    BitVec l.bits :=
  lowBits l.bits (Int.natAbs
    (extendedLane isUnsigned (VectorLanes.element a i l.bits) -
      extendedLane isUnsigned (VectorLanes.element b i l.bits)))

def absDiffUpdate {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b r : BitVec w) (i : Nat) :
    BitVec w :=
  VectorLanes.insert r i l.bits
    (VectorLanes.element r i l.bits + absDiffDiff l isUnsigned a b i)

def absDiffResult {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b seed : BitVec w) : BitVec w :=
  (List.range' 0 l.lanes).foldl (absDiffUpdate l isUnsigned a b) seed

def absDiffValue {w : Nat} (l : Shape w) (accumulate isUnsigned : Bool) (d n m : Fin 32)
    (r : Regs) : BitVec w :=
  absDiffResult l isUnsigned (SimdReg.readV n w r) (SimdReg.readV m w r)
    (if accumulate then SimdReg.readV d w r else 0)

def absDiffModel {w : Nat} (l : Shape w) (accumulate isUnsigned : Bool) (d n m : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_diff
    accumulate d.val w l.lanes l.bits m.val n.val isUnsigned

private abbrev DiffAcc (esize datasize : Nat) := BitVec esize × Int × Int × BitVec datasize

private noncomputable def absDiffBody {esize datasize : Nat} (isUnsigned : Bool)
    (a b : BitVec datasize) (e : Int) (acc : DiffAcc esize datasize) :
    SailM (ForInStep (DiffAcc esize datasize)) := do
  let (absdiff, element1, element2, result) := acc
  let next ← do
    let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let w__2 ← ((do (asl_Int w__1 isUnsigned)) : SailM Int)
    let element1 : Int := (w__2 : Int)
    let w__3 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__4 ← ((do (asl_Int w__3 isUnsigned)) : SailM Int)
    let element2 : Int := (w__4 : Int)
    let absdiff : BitVec esize :=
      Sail.BitVec.castWidth (integer_subrange (Int.natAbs (element1 -i element2)) (esize -i 1) 0)
    let w__5 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read result e esize))) :
      SailM (BitVec esize))
    let w__6 ← ((do (Elem_set result e esize (Sail.BitVec.castWidth (w__5 + absdiff)))) :
      SailM (BitVec datasize))
    let result := (w__6 : BitVec datasize)
    pure (absdiff, element1, element2, result)
  pure (.yield next)

private def absDiffStep {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w) (i : Nat)
    (st : DiffAcc l.bits w) : DiffAcc l.bits w :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  (absDiffDiff l isUnsigned a b i, x, y, absDiffUpdate l isUnsigned a b st.2.2.2 i)

private theorem absDiffBody_run {w : Nat} (l : Shape w) (isUnsigned : Bool) (a b : BitVec w)
    (i : Nat) (hi : i < l.lanes) (st : DiffAcc l.bits w) (s : State) :
    absDiffBody (esize := l.bits) isUnsigned a b i st s =
      .ok (.yield (absDiffStep l isUnsigned a b i st)) s := by
  have inside := l.inBounds i hi
  simp only [absDiffBody, absDiffStep, absDiffUpdate, absDiffDiff, lowBits,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run a i l.bits inside,
    element_run b i l.bits inside, element_run st.2.2.2 i l.bits inside,
    extendedLane_run l.width_pos, insert_run st.2.2.2 i l.bits _ inside,
    Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def absDiffLoop {esize datasize : Nat} (elements : Int) (isUnsigned : Bool)
    (a b : BitVec datasize) (initial : DiffAcc esize datasize) :
    SailM (DiffAcc esize datasize) :=
  let (absdiff, element1, element2, result) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (absdiff, element1, element2, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (absdiff, element1, element2, result) := loop_vars
        loop_vars ← do
          let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) :
            SailM (BitVec esize))
          let w__2 ← ((do (asl_Int w__1 isUnsigned)) : SailM Int)
          let element1 : Int := (w__2 : Int)
          let w__3 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let w__4 ← ((do (asl_Int w__3 isUnsigned)) : SailM Int)
          let element2 : Int := (w__4 : Int)
          let absdiff : BitVec esize :=
            Sail.BitVec.castWidth (integer_subrange (Int.natAbs (element1 -i element2))
              (esize -i 1) 0)
          let w__5 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read result e esize))) :
            SailM (BitVec esize))
          let w__6 ← ((do (Elem_set result e esize (Sail.BitVec.castWidth (w__5 + absdiff)))) :
            SailM (BitVec datasize))
          let result := (w__6 : BitVec datasize)
          pure (absdiff, element1, element2, result)
      pure loop_vars)) : SailM (BitVec esize × Int × Int × BitVec datasize))

private noncomputable def absDiffWrite {w : Nat} (l : Shape w) (isUnsigned : Bool) (d : Fin 32)
    (a b : BitVec w) (initial : DiffAcc l.bits w) : SailM Unit := do
  let final ← absDiffLoop (esize := l.bits) l.lanes isUnsigned a b initial
  V_set d.val w (Sail.BitVec.castWidth final.2.2.2)

private theorem absDiffWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {w : Nat} (l : Shape w) (isUnsigned : Bool) (d : Fin 32) (a b : BitVec w)
    (ad : BitVec l.bits) (e1 e2 : Int) (seed : BitVec w) (s : State) :
    absDiffWrite l isUnsigned d a b (ad, e1, e2, seed) s =
      V_set d.val w (absDiffResult l isUnsigned a b seed) s := by
  have loop : absDiffLoop (esize := l.bits) l.lanes isUnsigned a b (ad, e1, e2, seed) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (ad, e1, e2, seed)
        (absDiffBody (esize := l.bits) isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (absDiffBody (esize := l.bits) isUnsigned a b)
    (absDiffStep l isUnsigned a b) (ad, e1, e2, seed) s
    (fun i hi st => absDiffBody_run l isUnsigned a b i hi st s)
  unfold absDiffWrite absDiffResult
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : DiffAcc l.bits w) => a.2.2.2)
    (fun st i => absDiffStep l isUnsigned a b i st)
    (absDiffUpdate l isUnsigned a b)
    (by intros; rfl) (ad, e1, e2, seed)
  rw [proj]

private noncomputable def absDiffPhases {w : Nat} (l : Shape w) (accumulate isUnsigned : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val w))) : SailM (BitVec w))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4742) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4743) ())) : SailM Int)
  let ad ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4744)
    (Sail.Int.toNatChecked (l.bits : Int))))) : SailM (BitVec l.bits))
  let result ← ((do
    if (accumulate : Bool) then (do ((Sail.BitVec.castWidth) <$> (V_read d.val w)))
    else (pure (Sail.BitVec.castWidth (Zeros (n := w))))) : SailM (BitVec w))
  absDiffWrite l isUnsigned d a b (ad, e1, e2, result)

theorem absDiffModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {w : Nat} (l : Shape w) (accumulate isUnsigned : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (absDiffModel l accumulate isUnsigned d n m)
      [4742, 4743, 4744] d (absDiffValue l accumulate isUnsigned d n m) := by
  change VectorResult.ResultEquation (absDiffPhases l accumulate isUnsigned d n m)
    [4742, 4743, 4744] d (absDiffValue l accumulate isUnsigned d n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [absDiffPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    cases accumulate <;>
      simp only [absDiffPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
        Functor.map, EStateM.map, readV_run n w l.legal, readV_run m w l.legal,
        readV_run d w l.legal, occLabel_run, PreSail.undefined_bitvector_at,
        PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
        pure, EStateM.pure, Sail.BitVec.castWidth_eq, absDiffWrite_run, absDiffValue,
        BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte,
        Zeros] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
