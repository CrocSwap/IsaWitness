/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FixedBits
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` for `VectorArithmetic` wrapping integer ops (D934 / D937)

Proves the `__DecodeA64 = Prog.run` step equations for all 8 wrapping integer arithmetic forms
(`AbsScalar`, `AbsVector`, `NegScalar`, `NegVector`, `AddScalar`, `AddVector`, `SubScalar`,
`SubVector`) using `SimdSegments.decodeCertified` + `SimdKit.eodStep` + `RangeFold.Facts` +
`VectorHalves.Facts` + `VectorResult.Facts`.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap

/-! ## Shared `Shape` geometry & pure lane arithmetic (matching `Forms.VectorArithmetic`) -/

inductive Shape : Nat → Type where
  | scalar : Shape 64
  | vector {wide : Bool} (layout : Layout wide) : Shape (dataSize wide)

def shapeWidth (scalar wide : Bool) : Nat := if scalar then 64 else dataSize wide

def shapeOf (scalar wide : Bool) (size : BitVec 2) : Option (Shape (shapeWidth scalar wide)) :=
  match scalar with
  | true => if size == 3#2 then some .scalar else none
  | false => (Layout.fromEncoding size wide).map Shape.vector

namespace Shape
def bits {w : Nat} : Shape w → Nat
  | .scalar => 64
  | .vector l => l.bits

def lanes {w : Nat} : Shape w → Nat
  | .scalar => 1
  | .vector l => l.lanes

def packed {w : Nat} (g : Shape w) (laneValue : Nat → BitVec g.bits) : BitVec w :=
  (List.range' 0 g.lanes).foldl (fun result j => VectorLanes.insert result j g.bits (laneValue j)) 0

theorem legal {w : Nat} (g : Shape w) : SimdReg.Width w := by
  cases g with
  | scalar => simp [SimdReg.Width]
  | vector l => exact dataSize_legal _

theorem width_pos {w : Nat} (g : Shape w) : 0 < g.bits := by
  cases g with
  | scalar => decide
  | vector l => exact l.width_pos

theorem covers {w : Nat} (g : Shape w) : g.lanes * g.bits = w := by
  cases g with
  | scalar => decide
  | vector l => exact l.covers

theorem inBounds {w : Nat} (g : Shape w) (i : Nat) (hi : i < g.lanes) :
    (i + 1) * g.bits ≤ w := by
  cases g with
  | scalar => simp [lanes, bits] at hi ⊢; omega
  | vector l => exact l.srcBound i hi

end Shape

def unaryInt {size : Nat} (neg : Bool) (x : BitVec size) : Int :=
  if neg then -x.toInt else (x.toInt.natAbs : Int)

def lowBits (size : Nat) (x : Int) : BitVec size :=
  Sail.BitVec.castWidth (integer_subrange x ((size : Int) - 1) 0)

def unaryLane {w : Nat} (g : Shape w) (neg : Bool) (operand : BitVec w) (i : Nat) :
    BitVec g.bits :=
  lowBits g.bits (unaryInt neg (VectorLanes.element operand i g.bits))

def binaryLane {w : Nat} (g : Shape w) (sub : Bool) (a b : BitVec w) (i : Nat) : BitVec g.bits :=
  let x := VectorLanes.element a i g.bits
  let y := VectorLanes.element b i g.bits
  if sub then x - y else x + y

def unaryValue {w : Nat} (g : Shape w) (neg : Bool) (n : Fin 32) (r : Regs) : BitVec w :=
  g.packed (unaryLane g neg (SimdReg.readV n w r))

def binaryValue {w : Nat} (g : Shape w) (sub : Bool) (n m : Fin 32) (r : Regs) : BitVec w :=
  g.packed (binaryLane g sub (SimdReg.readV n w r) (SimdReg.readV m w r))

def unaryResult (scalar : Bool) (neg : Bool) (size : BitVec 2) (q : BitVec 1) (n : Fin 32)
    (r : Regs) : BitVec (shapeWidth scalar (q == 1#1)) :=
  match shapeOf scalar (q == 1#1) size with
  | none => 0
  | some g => unaryValue g neg n r

def binaryResult (scalar : Bool) (sub : Bool) (size : BitVec 2) (q : BitVec 1) (n m : Fin 32)
    (r : Regs) : BitVec (shapeWidth scalar (q == 1#1)) :=
  match shapeOf scalar (q == 1#1) size with
  | none => 0
  | some g => binaryValue g sub n m r

def unaryProg (scalar : Bool) (neg : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    Prog :=
  if (shapeOf scalar (q == 1#1) size).isSome then
    VectorResult.prog [3911, 3912] d (unaryResult scalar neg size q n)
  else .raise (fun _ => .Error_Undefined ())

def binaryProg (scalar : Bool) (sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    Prog :=
  if (shapeOf scalar (q == 1#1) size).isSome then
    VectorResult.prog [3915, 3916, 3917] d (binaryResult scalar sub size q n m)
  else .raise (fun _ => .Error_Undefined ())

/-! ## Loop & `ResultEquation` kernels (proved ONCE for all 8 forms) -/

private theorem laneLo (lane size : Nat) :
    Sail.Int.toNatChecked ((lane : Int) * (size : Int)) = lane * size := by
  have h : (0 : Int) ≤ (lane : Int) * (size : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simp only [Sail.Int.toNatChecked, Int.toNatChecked, h, ↓reduceIte]
  exact_mod_cast Int.toNat_natCast (lane * size)

private theorem laneHi (lane size : Nat) (pos : 0 < size) :
    Sail.Int.toNatChecked ((lane : Int) * (size : Int) + (size : Int) - 1) =
      lane * size + size - 1 := by
  have hmul : (0 : Int) ≤ (lane : Int) * (size : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have h : (0 : Int) ≤ (lane : Int) * (size : Int) + (size : Int) - 1 := by omega
  simp only [Sail.Int.toNatChecked, Int.toNatChecked, h, ↓reduceIte]
  have heq : (lane : Int) * (size : Int) + (size : Int) - 1 =
      ((lane * size + size - 1 : Nat) : Int) := by
    have : lane * size + size ≥ 1 := by omega
    omega
  rw [heq]; exact Int.toNat_natCast _

private theorem insert_aligned {width : Nat} (v : BitVec width) (lane size : Nat) (pos : 0 < size)
    (word : BitVec size) :
    VectorLanes.insert v lane size word =
      Sail.BitVec.updateSubrange' v (lane * size) size word := by
  have hlo : Sail.Int.toNatChecked ((lane : Int) * (size : Nat)) = lane * size := laneLo lane size
  have hhi : Sail.Int.toNatChecked (((lane : Int) + 1) * (size : Nat) - 1) =
      lane * size + size - 1 := by
    rw [Int.add_mul, Int.one_mul]; exact laneHi lane size pos
  unfold VectorLanes.insert Sail.BitVec.updateSubrange
  rw [hlo, hhi]
  have len : lane * size + size - 1 - lane * size + 1 = size := by omega
  exact (congrArg (fun k => Sail.BitVec.updateSubrange' v (lane * size) k
    (Sail.BitVec.castWidth word)) len).trans
    (congrArg (Sail.BitVec.updateSubrange' v (lane * size) size) (Sail.BitVec.castWidth_eq word))

private theorem fold_seed [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {size count width : Nat} (fill : Nat → BitVec size)
    (sizePos : 0 < size) (covers : count * size = width) (seed1 seed2 : BitVec width) :
    (List.range' 0 count).foldl
      (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j)) seed1 =
    (List.range' 0 count).foldl
      (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j)) seed2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  let lane := i / size
  have split : lane * size + i % size = i := by
    simpa [lane, Nat.mul_comm] using Nat.div_add_mod i size
  have offset : i % size < size := Nat.mod_lt _ sizePos
  have laneBound : lane < count := by
    by_cases lt : lane < count
    · exact lt
    have h : count * size ≤ lane * size := Nat.mul_le_mul_right size (by omega)
    omega
  have loop (lanes : List Nat) (a b : BitVec width)
      (ok : a.getLsbD i = b.getLsbD i ∨ ∃ j ∈ lanes, j * size ≤ i ∧ i < j * size + size) :
      (lanes.foldl (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j))
        a).getLsbD i =
      (lanes.foldl (fun r j => Sail.BitVec.updateSubrange' r (j * size) size (fill j))
        b).getLsbD i := by
    induction lanes generalizing a b with
    | nil =>
      rcases ok with h | ⟨_, hj, _⟩
      · exact h
      · cases hj
    | cons j rest ih =>
      simp only [List.foldl_cons]
      apply ih
      rw [hVH.getWrite _ _ _ _ hi, hVH.getWrite _ _ _ _ hi]
      split
      · exact Or.inl rfl
      · rename_i miss
        rcases ok with h | ⟨k, hk, hlo, hhi⟩
        · exact Or.inl h
        · rcases List.mem_cons.1 hk with rfl | hk
          · exact absurd ⟨hlo, hhi⟩ miss
          · exact Or.inr ⟨k, hk, hlo, hhi⟩
  exact loop (List.range' 0 count) seed1 seed2
    (Or.inr ⟨lane, List.mem_range'.mpr ⟨lane, laneBound, by simp⟩, by omega, by omega⟩)

theorem shape_fold_packed [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (g : Shape w) (fill : Nat → BitVec g.bits) (seed : BitVec w) :
    (List.range' 0 g.lanes).foldl (fun r j => VectorLanes.insert r j g.bits (fill j)) seed =
      g.packed fill := by
  have update : (fun r j => VectorLanes.insert (w := w) r j g.bits (fill j)) =
      fun r j => Sail.BitVec.updateSubrange' r (j * g.bits) g.bits (fill j) :=
    funext fun r => funext fun j => insert_aligned r j g.bits g.width_pos (fill j)
  rw [Shape.packed, update]
  exact fold_seed fill g.width_pos g.covers seed 0

private noncomputable def unaryBody {w size : Nat} (neg : Bool) (operand : BitVec w)
    (i : Int) (acc : Int × BitVec w) : SailM (ForInStep (Int × BitVec w)) := do
  let (_, result) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand i size))) :
      SailM (BitVec size))
    let element : Int := (BitVec.toInt w__0 : Int)
    let element : Int := if (neg : Bool) then Neg.neg element else Int.natAbs element
    let w__1 ← ((do (Elem_set result i size
      (Sail.BitVec.castWidth (integer_subrange element (size -i 1) 0)))) : SailM (BitVec w))
    let result := (w__1 : BitVec w)
    pure (element, result)
  pure (.yield next)

private noncomputable def binaryBody {w size : Nat} (sub_op : Bool)
    (operand1 operand2 : BitVec w) (i : Int) (acc : BitVec size × BitVec size × BitVec w) :
    SailM (ForInStep (BitVec size × BitVec size × BitVec w)) := do
  let (_, _, result) := acc
  let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand1 i size))) :
    SailM (BitVec size))
  let element1 := (w__0 : BitVec size)
  let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand2 i size))) :
    SailM (BitVec size))
  let element2 := (w__1 : BitVec size)
  let result ← ((do
    if (sub_op : Bool) then
      (do (Elem_set result i size (Sail.BitVec.castWidth (element1 - element2))))
    else
      (do (Elem_set result i size (Sail.BitVec.castWidth (element1 + element2))))) :
    SailM (BitVec w))
  let next ← pure (element1, element2, result)
  pure (.yield next)

private noncomputable def unaryLoop {datasize esize : Nat} (elements : Int) (neg : Bool)
    (operand : BitVec datasize) (element : Int) (result : BitVec datasize) :
    SailM (Int × BitVec datasize) :=
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand e esize))) :
            SailM (BitVec esize))
          let element : Int := (BitVec.toInt w__0 : Int)
          let element : Int := if (neg : Bool) then Neg.neg element else Int.natAbs element
          let w__1 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (integer_subrange element (esize -i 1) 0)))) :
            SailM (BitVec datasize))
          let result := (w__1 : BitVec datasize)
          pure (element, result)
      pure loop_vars)) : SailM (Int × BitVec datasize))

private noncomputable def binaryLoop {datasize esize : Nat} (elements : Int) (sub_op : Bool)
    (operand1 operand2 : BitVec datasize) (element1 element2 : BitVec esize)
    (result : BitVec datasize) :
    SailM (BitVec esize × BitVec esize × BitVec datasize) :=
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
          let result ← ((do
            if (sub_op : Bool) then
              (do (Elem_set result e esize (Sail.BitVec.castWidth (element1 - element2))))
            else
              (do (Elem_set result e esize (Sail.BitVec.castWidth (element1 + element2))))) :
            SailM (BitVec datasize))
          pure (element1, element2, result)
      pure loop_vars)) : SailM (BitVec esize × BitVec esize × BitVec datasize))

private def unaryStep {w : Nat} (g : Shape w) (neg : Bool) (operand : BitVec w)
    (acc : Int × BitVec w) (i : Nat) : Int × BitVec w :=
  (unaryInt neg (VectorLanes.element operand i g.bits),
    VectorLanes.insert acc.2 i g.bits (unaryLane g neg operand i))

private def binaryStep {w : Nat} (g : Shape w) (sub : Bool) (a b : BitVec w)
    (acc : BitVec g.bits × BitVec g.bits × BitVec w) (i : Nat) :
    BitVec g.bits × BitVec g.bits × BitVec w :=
  (VectorLanes.element a i g.bits, VectorLanes.element b i g.bits,
    VectorLanes.insert acc.2.2 i g.bits (binaryLane g sub a b i))

private theorem unaryBody_run {w : Nat} (g : Shape w) (neg : Bool) (operand : BitVec w)
    (i : Nat) (hi : i < g.lanes) (acc : Int × BitVec w) (s : State) :
    unaryBody (size := g.bits) neg operand i acc s =
      .ok (.yield (unaryStep g neg operand acc i)) s := by
  have inside := g.inBounds i hi
  cases neg <;>
    simp only [unaryBody, unaryStep, unaryLane, unaryInt, lowBits, bind, EStateM.bind,
      Functor.map, EStateM.map, element_run operand i g.bits inside, Sail.BitVec.castWidth_eq,
      insert_run acc.2 i g.bits _ inside, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure] <;>
    rfl

private theorem binaryBody_run {w : Nat} (g : Shape w) (sub : Bool) (a b : BitVec w)
    (i : Nat) (hi : i < g.lanes) (acc : BitVec g.bits × BitVec g.bits × BitVec w) (s : State) :
    binaryBody (size := g.bits) sub a b i acc s =
      .ok (.yield (binaryStep g sub a b acc i)) s := by
  have inside := g.inBounds i hi
  cases sub <;>
    simp only [binaryBody, binaryStep, binaryLane, bind, EStateM.bind, Functor.map, EStateM.map,
      element_run a i g.bits inside, element_run b i g.bits inside, Sail.BitVec.castWidth_eq,
      insert_run acc.2.2 i g.bits _ inside, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]

private theorem forgetUnary {w : Nat} (g : Shape w) (neg : Bool) (operand seed : BitVec w)
    (a : Int) (lanes : List Nat) :
    (lanes.foldl (unaryStep g neg operand) (a, seed)).2 =
      lanes.foldl (fun r j => VectorLanes.insert r j g.bits (unaryLane g neg operand j)) seed := by
  induction lanes generalizing a seed with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.foldl_cons, unaryStep]
    exact ih _ _

private theorem forgetBinary {w : Nat} (g : Shape w) (sub : Bool) (a b seed : BitVec w)
    (x y : BitVec g.bits) (lanes : List Nat) :
    (lanes.foldl (binaryStep g sub a b) (x, y, seed)).2.2 =
      lanes.foldl (fun r j => VectorLanes.insert r j g.bits (binaryLane g sub a b j)) seed := by
  induction lanes generalizing x y seed with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.foldl_cons, binaryStep]
    exact ih _ _ _

private theorem unaryLoop_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (g : Shape w) (neg : Bool) (operand seed : BitVec w) (init : Int) (s : State) :
    (do let out ← unaryLoop (esize := g.bits) g.lanes neg operand init seed
        pure out.2 : SailM (BitVec w)) s =
      .ok (g.packed (unaryLane g neg operand)) s := by
  have hloop := rangeFold_run g.lanes (unaryBody (size := g.bits) neg operand)
    (fun i acc => unaryStep g neg operand acc i) (init, seed) s
    (fun i hi acc => unaryBody_run g neg operand i hi acc s)
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (init, seed)
      (unaryBody (size := g.bits) neg operand))
    (fun v => pure v)) (fun out => pure out.2) s = _
  simp only [EStateM.bind, hloop, pure, EStateM.pure, forgetUnary, shape_fold_packed]

private theorem binaryLoop_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (g : Shape w) (sub : Bool) (a b seed : BitVec w)
    (e1 e2 : BitVec g.bits) (s : State) :
    (do let out ← binaryLoop (esize := g.bits) g.lanes sub a b e1 e2 seed
        pure out.2.2 : SailM (BitVec w)) s =
      .ok (g.packed (binaryLane g sub a b)) s := by
  have hloop := rangeFold_run g.lanes (binaryBody (size := g.bits) sub a b)
    (fun i acc => binaryStep g sub a b acc i) (e1, e2, seed) s
    (fun i hi acc => binaryBody_run g sub a b i hi acc s)
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds g.lanes) (e1, e2, seed)
      (binaryBody (size := g.bits) sub a b))
    (fun v => pure v)) (fun out => pure out.2.2) s = _
  simp only [EStateM.bind, hloop, pure, EStateM.pure, forgetBinary, shape_fold_packed]

private noncomputable def unaryModel {w : Nat} (g : Shape w) (neg : Bool) (d n : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd d.val w g.lanes g.bits n.val neg

private noncomputable def binaryModel {w : Nat} (g : Shape w) (sub : Bool) (d n m : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
    d.val w g.lanes g.bits m.val n.val sub

private noncomputable def unaryWrite {w : Nat} (g : Shape w) (neg : Bool) (d : Fin 32)
    (operand seed : BitVec w) (init : Int) : SailM Unit := do
  let out ← unaryLoop (esize := g.bits) g.lanes neg operand init seed
  V_set d.val w (Sail.BitVec.castWidth out.2)

private theorem unaryWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (g : Shape w) (neg : Bool) (d : Fin 32) (operand seed : BitVec w) (init : Int)
    (s : State) :
    unaryWrite g neg d operand seed init s =
      V_set d.val w (g.packed (unaryLane g neg operand)) s := by
  have h := unaryLoop_run g neg operand seed init s
  cases ran : unaryLoop (esize := g.bits) g.lanes neg operand init seed s with
  | error e t => simp only [bind, EStateM.bind, ran] at h; cases h
  | ok res t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨hv, ht⟩ := h; subst t
    simp only [unaryWrite, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, hv]

private noncomputable def binaryWrite {w : Nat} (g : Shape w) (sub : Bool) (d : Fin 32)
    (a b seed : BitVec w) (e1 e2 : BitVec g.bits) : SailM Unit := do
  let out ← binaryLoop (esize := g.bits) g.lanes sub a b e1 e2 seed
  V_set d.val w (Sail.BitVec.castWidth out.2.2)

private theorem binaryWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (g : Shape w) (sub : Bool) (d : Fin 32) (a b seed : BitVec w)
    (e1 e2 : BitVec g.bits) (s : State) :
    binaryWrite g sub d a b seed e1 e2 s =
      V_set d.val w (g.packed (binaryLane g sub a b)) s := by
  have h := binaryLoop_run g sub a b seed e1 e2 s
  cases ran : binaryLoop (esize := g.bits) g.lanes sub a b e1 e2 seed s with
  | error e t => simp only [bind, EStateM.bind, ran] at h; cases h
  | ok res t =>
    simp only [bind, EStateM.bind, ran, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨hv, ht⟩ := h; subst t
    simp only [binaryWrite, bind, EStateM.bind, ran, Sail.BitVec.castWidth_eq, hv]

private noncomputable def unaryPhases {w : Nat} (g : Shape w) (neg : Bool) (d n : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let operand ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let seed ← ((do (Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 3911)
    (Sail.Int.toNatChecked (w : Int)))) : SailM (BitVec w))
  let init ← ((do (undefined_int_at (← PreSail.occLabel 3912) ())) : SailM Int)
  unaryWrite g neg d operand seed init

private noncomputable def binaryPhases {w : Nat} (g : Shape w) (sub : Bool) (d n m : Fin 32) :
    SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← Sail.BitVec.castWidth (m := w) <$> V_read n.val w
  let b ← Sail.BitVec.castWidth (m := w) <$> V_read m.val w
  let seed ← ((do (Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 3915)
    (Sail.Int.toNatChecked (w : Int)))) : SailM (BitVec w))
  let e1 ← ((do (Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 3916)
    (Sail.Int.toNatChecked (g.bits : Int)))) : SailM (BitVec g.bits))
  let e2 ← ((do (Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 3917)
    (Sail.Int.toNatChecked (g.bits : Int)))) : SailM (BitVec g.bits))
  binaryWrite g sub d a b seed e1 e2

private theorem unaryModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (g : Shape w) (neg : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (unaryModel g neg d n) [3911, 3912] d (unaryValue g neg n) := by
  change VectorResult.ResultEquation (unaryPhases g neg d n) [3911, 3912] d (unaryValue g neg n)
  intro s
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [unaryPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [unaryPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, Sail.BitVec.castWidth_eq, unaryWrite_run, unaryValue,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

private theorem binaryModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (g : Shape w) (sub : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (binaryModel g sub d n m) [3915, 3916, 3917] d
      (binaryValue g sub n m) := by
  change VectorResult.ResultEquation (binaryPhases g sub d n m) [3915, 3916, 3917] d
    (binaryValue g sub n m)
  intro s
  have read (i : Fin 32) (t : State) := readV_run i w g.legal t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [binaryPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [binaryPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      Sail.BitVec.castWidth_eq, binaryWrite_run, binaryValue, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil]

private noncomputable def unaryModelFor (scalar neg : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match shapeOf scalar (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => unaryModel g neg d n

private noncomputable def binaryModelFor (scalar sub : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match shapeOf scalar (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => binaryModel g sub d n m

private theorem unaryModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (scalar neg : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    unaryModelFor scalar neg size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (unaryProg scalar neg size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : shapeOf scalar (q == 1#1) size with
  | none =>
    simp only [unaryModelFor, unaryProg, hsh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some g =>
    simp only [unaryModelFor, unaryProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : unaryResult scalar neg size q n = unaryValue g neg n := by
      funext r; simp only [unaryResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal (unaryModel_run g neg d n) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem binaryModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (scalar sub : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    binaryModelFor scalar sub size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (binaryProg scalar sub size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : shapeOf scalar (q == 1#1) size with
  | none =>
    simp only [binaryModelFor, binaryProg, hsh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rfl
  | some g =>
    simp only [binaryModelFor, binaryProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : binaryResult scalar sub size q n m = binaryValue g sub n m := by
      funext r; simp only [binaryResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal (binaryModel_run g sub d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  have xs : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases xs with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

/-! ## Step theorems for all 8 wrapping arithmetic forms -/

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem step_absScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd.mask =
      Form.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd.value)
    (hsz : fld word 22 2 = size) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (unaryProg true false size 0#1 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (unaryModelFor_run ready true false size 0#1 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨0, by change 0 < 39; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x5E20B800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 2 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd,
      unaryModelFor, shapeOf, unaryModel, Shape.bits, Shape.lanes, shapeWidth,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_absVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd.mask =
      Form.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (unaryProg false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (unaryModelFor_run ready false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨1, by change 1 < 39; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E20B800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 3 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd,
      unaryModelFor, shapeOf, Layout.fromEncoding, unaryModel, Shape.bits, Shape.lanes,
      Layout.bits, Layout.lanes, Layout.pairs, shapeWidth, dataSize, Option.map,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_negScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd.mask =
      Form.neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd.value)
    (hsz : fld word 22 2 = size) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (unaryProg true true size 0#1 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (unaryModelFor_run ready true true size 0#1 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨2, by change 2 < 39; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x7E20B800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 4 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd,
      unaryModelFor, shapeOf, unaryModel, Shape.bits, Shape.lanes, shapeWidth,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_negVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&&
      Form.neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd.mask =
      Form.neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd.value)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        Form.neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd.seeIndex r)
        [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (unaryProg false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (unaryModelFor_run ready false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨3, by change 3 < 39; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E20B800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 5 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd,
      unaryModelFor, shapeOf, Layout.fromEncoding, unaryModel, Shape.bits, Shape.lanes,
      Layout.bits, Layout.lanes, Layout.pairs, shapeWidth, dataSize, Option.map,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_addScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd =
      Form.value
      Form.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd)
    (hsz : fld word 22 2 = size) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (binaryProg true false size 0#1 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (binaryModelFor_run ready true false size 0#1 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨4, by change 4 < 39; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x5E208400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 10 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd,
      binaryModelFor, shapeOf, binaryModel, Shape.bits, Shape.lanes, shapeWidth,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_addVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd =
      Form.value
      Form.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (binaryProg false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (binaryModelFor_run ready false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨5, by change 5 < 39; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E208400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 11 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
      binaryModelFor, shapeOf, Layout.fromEncoding, binaryModel, Shape.bits, Shape.lanes,
      Layout.bits, Layout.lanes, Layout.pairs, shapeWidth, dataSize, Option.map,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_subScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd =
      Form.value
      Form.sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd)
    (hsz : fld word 22 2 = size) (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (binaryProg true true size 0#1 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (binaryModelFor_run ready true true size 0#1 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨6, by change 6 < 39; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x7E208400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 12 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd,
      binaryModelFor, shapeOf, binaryModel, Shape.bits, Shape.lanes, shapeWidth,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_subVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd =
      Form.value
      Form.sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (binaryProg false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
            ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (binaryModelFor_run ready false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
      ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨7, by change 7 < 39; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E208400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 13 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1)
    (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
      binaryModelFor, shapeOf, Layout.fromEncoding, binaryModel, Shape.bits, Shape.lanes,
      Layout.bits, Layout.lanes, Layout.pairs, shapeWidth, dataSize, Option.map,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
