/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` integer comparisons (D934 / D937)

Proves `zeroShapeModel_run`, `bitwiseShapeModel_run`, and `orderedShapeModel_run` once for all
22 integer compare forms (`CmeqZero`, `CmgeZero`, `CmgtZero`, `CmleZero`, `CmltZero`, `CmeqReg`,
`Cmtst`, `CmgeReg`, `CmgtReg`, `Cmhi`, `Cmhs`, scalar + vector).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel

def extendedLane (isUnsigned : Bool) {n : Nat} (x : BitVec n) : Int :=
  if isUnsigned then (x.toNat : Int) else x.toInt

private theorem fold_project {α β γ : Type} (xs : List γ) (proj : α → β)
    (stepA : α → γ → α) (stepB : β → γ → β)
    (comm : ∀ a x, proj (stepA a x) = stepB (proj a) x) (init : α) :
    proj (xs.foldl stepA init) = xs.foldl stepB (proj init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, comm]

/-! ## 1. Zero comparisons (10 forms) -/

def zeroSites (negativeFamily : Bool) : List Nat :=
  if negativeFamily then [4051, 4052, 4053] else [4032, 4033, 4034]

def testZero (comparison : CompareOp) (element : Int) : Bool :=
  match comparison with
  | .CompareOp_GT => element >b 0
  | .CompareOp_GE => element ≥b 0
  | .CompareOp_EQ => element == 0
  | .CompareOp_LE => element ≤b 0
  | .CompareOp_LT => element <b 0

def zeroLane {w : Nat} (l : Shape w) (comparison : CompareOp)
    (operand : BitVec w) (i : Nat) : BitVec l.bits :=
  if testZero comparison (VectorLanes.element operand i l.bits).toInt then
    Ones (n := l.bits)
  else Zeros (n := l.bits)

def zeroShapeValue {w : Nat} (l : Shape w) (comparison : CompareOp) (n : Fin 32) (r : Regs) :
    BitVec w :=
  l.packed (zeroLane l comparison (SimdReg.readV n w r))

def zeroShapeModel {w : Nat} (l : Shape w) (negativeFamily : Bool) (comparison : CompareOp)
    (d n : Fin 32) : SailM Unit :=
  if negativeFamily then
    execute_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd
      comparison d.val w l.lanes l.bits n.val
  else
    execute_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
      comparison d.val w l.lanes l.bits n.val

private abbrev ZeroAcc (_esize datasize : Nat) := Int × BitVec datasize × Bool

private noncomputable def zeroBody {esize datasize : Nat} (comparison : CompareOp)
    (operand : BitVec datasize) (e : Int) (acc : ZeroAcc esize datasize) :
    SailM (ForInStep (ZeroAcc esize datasize)) := do
  let (element, result, test_passed) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand e esize))) :
      SailM (BitVec esize))
    let element : Int := (BitVec.toInt w__0 : Int)
    let test_passed : Bool :=
      match comparison with
      | .CompareOp_GT => (element >b 0)
      | .CompareOp_GE => (element ≥b 0)
      | .CompareOp_EQ => (element == 0)
      | .CompareOp_LE => (element ≤b 0)
      | .CompareOp_LT => (element <b 0)
    let w__1 ← ((do (Elem_set result e esize
      (Sail.BitVec.castWidth (if (test_passed : Bool)
        then Ones (n := esize) else Zeros (n := esize))))) : SailM (BitVec datasize))
    let result := (w__1 : BitVec datasize)
    pure (element, result, test_passed)
  pure (.yield next)

private def zeroStep {w : Nat} (l : Shape w) (comparison : CompareOp) (operand : BitVec w)
    (i : Nat) (st : ZeroAcc l.bits w) : ZeroAcc l.bits w :=
  let x := (VectorLanes.element operand i l.bits).toInt
  (x, VectorLanes.insert st.2.1 i l.bits (zeroLane l comparison operand i),
    testZero comparison x)

private theorem extendedLane_run {n : Nat} (pos : 0 < n) (isUnsigned : Bool) (x : BitVec n)
    (s : State) :
    asl_Int x isUnsigned s = .ok (extendedLane isUnsigned x) s := by
  cases isUnsigned <;>
    simp [asl_Int, extendedLane, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
      PreSail.assert, Sail.BitVec.length, pos] <;> rfl

private theorem zeroBody_run {w : Nat} (l : Shape w) (comparison : CompareOp)
    (operand : BitVec w) (i : Nat) (hi : i < l.lanes) (st : ZeroAcc l.bits w) (s : State) :
    zeroBody comparison operand i st s = .ok (.yield (zeroStep l comparison operand i st)) s := by
  have inside := l.inBounds i hi
  have read := element_run operand i l.bits inside s
  have write (x : BitVec l.bits) := insert_run st.2.1 i l.bits x inside s
  cases comparison <;>
    simp only [zeroBody, zeroStep, zeroLane, testZero, bind, EStateM.bind, Functor.map, EStateM.map,
      read, write, Sail.BitVec.castWidth_eq, pure, EStateM.pure] <;> rfl

private noncomputable def zeroLoop {esize datasize : Nat} (elements : Int) (comparison : CompareOp)
    (operand : BitVec datasize) (initial : ZeroAcc esize datasize) :
    SailM (ZeroAcc esize datasize) :=
  let (element, result, test_passed) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element, result, test_passed)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element, result, test_passed) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read operand e esize))) :
            SailM (BitVec esize))
          let element : Int := (BitVec.toInt w__0 : Int)
          let test_passed : Bool :=
            match comparison with
            | .CompareOp_GT => (element >b 0)
            | .CompareOp_GE => (element ≥b 0)
            | .CompareOp_EQ => (element == 0)
            | .CompareOp_LE => (element ≤b 0)
            | .CompareOp_LT => (element <b 0)
          let w__1 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (if (test_passed : Bool)
              then Ones (n := esize) else Zeros (n := esize))))) : SailM (BitVec datasize))
          let result := (w__1 : BitVec datasize)
          pure (element, result, test_passed)
      pure loop_vars)) : SailM (Int × BitVec datasize × Bool))

private noncomputable def zeroWrite {w : Nat} (l : Shape w) (comparison : CompareOp) (d : Fin 32)
    (operand : BitVec w) (initial : ZeroAcc l.bits w) : SailM Unit := do
  let final ← zeroLoop (esize := l.bits) l.lanes comparison operand initial
  V_set d.val w (Sail.BitVec.castWidth final.2.1)

private theorem zeroWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (comparison : CompareOp) (d : Fin 32) (operand : BitVec w)
    (elem : Int) (seed : BitVec w) (mark : Bool) (s : State) :
    zeroWrite l comparison d operand (elem, seed, mark) s =
      V_set d.val w (l.packed (zeroLane l comparison operand)) s := by
  have loop : zeroLoop (esize := l.bits) l.lanes comparison operand (elem, seed, mark) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (elem, seed, mark)
        (zeroBody (esize := l.bits) comparison operand)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (zeroBody (esize := l.bits) comparison operand)
    (zeroStep l comparison operand) (elem, seed, mark) s
    (fun i hi st => zeroBody_run l comparison operand i hi st s)
  unfold zeroWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : ZeroAcc l.bits w) => a.2.1)
    (fun a i => zeroStep l comparison operand i a)
    (fun r i => VectorLanes.insert r i l.bits (zeroLane l comparison operand i))
    (by intros; rfl) (elem, seed, mark)
  rw [proj, shape_fold_packed]

private noncomputable def zeroPhases {w : Nat} (l : Shape w) (negFam : Bool)
    (comparison : CompareOp) (d n : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let operand ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let s0 := if negFam then 4051 else 4032
  let s1 := if negFam then 4052 else 4033
  let s2 := if negFam then 4053 else 4034
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel s0)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let element ← ((do (undefined_int_at (← PreSail.occLabel s1) ())) : SailM Int)
  let test_passed ← ((do (undefined_bool_at (← PreSail.occLabel s2) ())) : SailM Bool)
  zeroWrite l comparison d operand (element, result, test_passed)

theorem zeroShapeModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (negFam : Bool) (comparison : CompareOp) (d n : Fin 32) :
    VectorResult.ResultEquation (zeroShapeModel l negFam comparison d n) (zeroSites negFam) d
      (zeroShapeValue l comparison n) := by
  have phases : zeroShapeModel l negFam comparison d n = zeroPhases l negFam comparison d n := by
    cases negFam <;> rfl
  rw [phases]
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [zeroPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    cases negFam <;>
      simp only [zeroPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
        Functor.map, EStateM.map, readV_run n w l.legal, occLabel_run,
        PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.undefined_bool_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        Sail.BitVec.castWidth_eq, zeroWrite_run, zeroShapeValue, zeroSites, BtiStep.bumpsState,
        List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte]

/-! ## 2. Bitwise comparisons (`CmeqReg`, `Cmtst`, scalar + vector; 4 forms) -/

def bitwiseLane {w : Nat} (l : Shape w) (andTest : Bool) (a b : BitVec w) (i : Nat) :
    BitVec l.bits :=
  let x := VectorLanes.element a i l.bits
  let y := VectorLanes.element b i l.bits
  if (if andTest then !(IsZero (x &&& y)) else x == y) then
    Ones (n := l.bits)
  else Zeros (n := l.bits)

def bitwiseShapeValue {w : Nat} (l : Shape w) (andTest : Bool) (n m : Fin 32) (r : Regs) :
    BitVec w :=
  l.packed (bitwiseLane l andTest (SimdReg.readV n w r) (SimdReg.readV m w r))

def bitwiseShapeModel {w : Nat} (l : Shape w) (andTest : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
    andTest d.val w l.lanes l.bits m.val n.val

private abbrev BitwiseAcc (esize datasize : Nat) :=
  BitVec esize × BitVec esize × BitVec datasize × Bool

private noncomputable def bitwiseBody {esize datasize : Nat} (andTest : Bool)
    (a b : BitVec datasize) (e : Int) (acc : BitwiseAcc esize datasize) :
    SailM (ForInStep (BitwiseAcc esize datasize)) := do
  let (element1, element2, result, test_passed) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let element1 := (w__0 : BitVec esize)
    let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let element2 := (w__1 : BitVec esize)
    let test_passed : Bool :=
      if (andTest : Bool) then !(IsZero (element1 &&& element2)) else element1 == element2
    let w__2 ← ((do (Elem_set result e esize
      (Sail.BitVec.castWidth (if (test_passed : Bool)
        then Ones (n := esize) else Zeros (n := esize))))) : SailM (BitVec datasize))
    let result := (w__2 : BitVec datasize)
    pure (element1, element2, result, test_passed)
  pure (.yield next)

private def bitwiseStep {w : Nat} (l : Shape w) (andTest : Bool) (a b : BitVec w) (i : Nat)
    (st : BitwiseAcc l.bits w) : BitwiseAcc l.bits w :=
  let x := VectorLanes.element a i l.bits
  let y := VectorLanes.element b i l.bits
  let passes := if andTest then !(IsZero (x &&& y)) else x == y
  (x, y, VectorLanes.insert st.2.2.1 i l.bits (bitwiseLane l andTest a b i), passes)

private theorem bitwiseBody_run {w : Nat} (l : Shape w) (andTest : Bool) (a b : BitVec w)
    (i : Nat) (hi : i < l.lanes) (st : BitwiseAcc l.bits w) (s : State) :
    bitwiseBody andTest a b i st s = .ok (.yield (bitwiseStep l andTest a b i st)) s := by
  have inside := l.inBounds i hi
  simp only [bitwiseBody, bitwiseStep, bitwiseLane, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run a i l.bits inside, element_run b i l.bits inside,
    insert_run st.2.2.1 i l.bits _ inside, Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def bitwiseLoop {esize datasize : Nat} (elements : Int) (andTest : Bool)
    (a b : BitVec datasize) (initial : BitwiseAcc esize datasize) :
    SailM (BitwiseAcc esize datasize) :=
  let (element1, element2, result, test_passed) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result, test_passed)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result, test_passed) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) :
            SailM (BitVec esize))
          let element1 := (w__0 : BitVec esize)
          let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let element2 := (w__1 : BitVec esize)
          let test_passed : Bool :=
            if (andTest : Bool) then !(IsZero (element1 &&& element2)) else element1 == element2
          let w__2 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (if (test_passed : Bool)
              then Ones (n := esize) else Zeros (n := esize))))) : SailM (BitVec datasize))
          let result := (w__2 : BitVec datasize)
          pure (element1, element2, result, test_passed)
      pure loop_vars)) : SailM (BitVec esize × BitVec esize × BitVec datasize × Bool))

private noncomputable def bitwiseWrite {w : Nat} (l : Shape w) (andTest : Bool) (d : Fin 32)
    (a b : BitVec w) (initial : BitwiseAcc l.bits w) : SailM Unit := do
  let final ← bitwiseLoop (esize := l.bits) l.lanes andTest a b initial
  V_set d.val w (Sail.BitVec.castWidth final.2.2.1)

private theorem bitwiseWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (andTest : Bool) (d : Fin 32) (a b : BitVec w)
    (e1 e2 : BitVec l.bits) (seed : BitVec w) (mark : Bool) (s : State) :
    bitwiseWrite l andTest d a b (e1, e2, seed, mark) s =
      V_set d.val w (l.packed (bitwiseLane l andTest a b)) s := by
  have loop : bitwiseLoop (esize := l.bits) l.lanes andTest a b (e1, e2, seed, mark) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, seed, mark)
        (bitwiseBody (esize := l.bits) andTest a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (bitwiseBody (esize := l.bits) andTest a b)
    (bitwiseStep l andTest a b) (e1, e2, seed, mark) s
    (fun i hi st => bitwiseBody_run l andTest a b i hi st s)
  unfold bitwiseWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : BitwiseAcc l.bits w) => a.2.2.1)
    (fun st i => bitwiseStep l andTest a b i st)
    (fun r i => VectorLanes.insert r i l.bits (bitwiseLane l andTest a b i))
    (by intros; rfl) (e1, e2, seed, mark)
  rw [proj, shape_fold_packed]

private noncomputable def bitwisePhases {w : Nat} (l : Shape w) (andTest : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val w))) : SailM (BitVec w))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4043)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let e1 ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4044)
    (Sail.Int.toNatChecked (l.bits : Int))))) : SailM (BitVec l.bits))
  let e2 ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4045)
    (Sail.Int.toNatChecked (l.bits : Int))))) : SailM (BitVec l.bits))
  let mark ← ((do (undefined_bool_at (← PreSail.occLabel 4046) ())) : SailM Bool)
  bitwiseWrite l andTest d a b (e1, e2, result, mark)

theorem bitwiseShapeModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (andTest : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (bitwiseShapeModel l andTest d n m) [4043, 4044, 4045, 4046] d
      (bitwiseShapeValue l andTest n m) := by
  change VectorResult.ResultEquation (bitwisePhases l andTest d n m) [4043, 4044, 4045, 4046] d
    (bitwiseShapeValue l andTest n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [bitwisePhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [bitwisePhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n w l.legal, readV_run m w l.legal, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      bitwiseWrite_run, bitwiseShapeValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

/-! ## 3. Ordered comparisons (`CmgeReg`, `CmgtReg`, `Cmhi`, `Cmhs`, scalar + vector; 8 forms) -/

def orderedLane {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool) (a b : BitVec w) (i : Nat) :
    BitVec l.bits :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  if (if cmpEq then x ≥b y else x >b y) then Ones (n := l.bits) else Zeros (n := l.bits)

def orderedShapeValue {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool) (n m : Fin 32)
    (r : Regs) : BitVec w :=
  l.packed (orderedLane l cmpEq isUnsigned (SimdReg.readV n w r) (SimdReg.readV m w r))

def orderedShapeModel {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool) (d n m : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
    cmpEq d.val w l.lanes l.bits m.val n.val isUnsigned

private abbrev OrderedAcc (_esize datasize : Nat) := Int × Int × BitVec datasize × Bool

private noncomputable def orderedBody {esize datasize : Nat} (cmpEq isUnsigned : Bool)
    (a b : BitVec datasize) (e : Int) (acc : OrderedAcc esize datasize) :
    SailM (ForInStep (OrderedAcc esize datasize)) := do
  let (element1, element2, result, test_passed) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
    let element1 : Int := (w__1 : Int)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
    let element2 : Int := (w__3 : Int)
    let test_passed : Bool := if (cmpEq : Bool) then element1 ≥b element2 else element1 >b element2
    let w__4 ← ((do (Elem_set result e esize
      (Sail.BitVec.castWidth (if (test_passed : Bool)
        then Ones (n := esize) else Zeros (n := esize))))) : SailM (BitVec datasize))
    let result := (w__4 : BitVec datasize)
    pure (element1, element2, result, test_passed)
  pure (.yield next)

private def orderedStep {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool) (a b : BitVec w)
    (i : Nat) (st : OrderedAcc l.bits w) : OrderedAcc l.bits w :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  let passes := if cmpEq then x ≥b y else x >b y
  (x, y, VectorLanes.insert st.2.2.1 i l.bits (orderedLane l cmpEq isUnsigned a b i), passes)

private theorem orderedBody_run {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool) (a b : BitVec w)
    (i : Nat) (hi : i < l.lanes) (st : OrderedAcc l.bits w) (s : State) :
    orderedBody cmpEq isUnsigned a b i st s =
      .ok (.yield (orderedStep l cmpEq isUnsigned a b i st)) s := by
  have inside := l.inBounds i hi
  simp only [orderedBody, orderedStep, orderedLane, bind, EStateM.bind, Functor.map,
    EStateM.map, element_run a i l.bits inside, element_run b i l.bits inside,
    extendedLane_run l.width_pos, insert_run st.2.2.1 i l.bits _ inside,
    Sail.BitVec.castWidth_eq, pure, EStateM.pure]

private noncomputable def orderedLoop {esize datasize : Nat} (elements : Int)
    (cmpEq isUnsigned : Bool) (a b : BitVec datasize) (initial : OrderedAcc esize datasize) :
    SailM (OrderedAcc esize datasize) :=
  let (element1, element2, result, test_passed) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result, test_passed)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result, test_passed) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) :
            SailM (BitVec esize))
          let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
          let element1 : Int := (w__1 : Int)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
          let element2 : Int := (w__3 : Int)
          let test_passed : Bool :=
            if (cmpEq : Bool) then element1 ≥b element2 else element1 >b element2
          let w__4 ← ((do (Elem_set result e esize
            (Sail.BitVec.castWidth (if (test_passed : Bool)
              then Ones (n := esize) else Zeros (n := esize))))) : SailM (BitVec datasize))
          let result := (w__4 : BitVec datasize)
          pure (element1, element2, result, test_passed)
      pure loop_vars)) : SailM (Int × Int × BitVec datasize × Bool))

private noncomputable def orderedWrite {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool)
    (d : Fin 32) (a b : BitVec w) (initial : OrderedAcc l.bits w) : SailM Unit := do
  let final ← orderedLoop (esize := l.bits) l.lanes cmpEq isUnsigned a b initial
  V_set d.val w (Sail.BitVec.castWidth final.2.2.1)

private theorem orderedWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool) (d : Fin 32) (a b : BitVec w)
    (e1 e2 : Int) (seed : BitVec w) (mark : Bool) (s : State) :
    orderedWrite l cmpEq isUnsigned d a b (e1, e2, seed, mark) s =
      V_set d.val w (l.packed (orderedLane l cmpEq isUnsigned a b)) s := by
  have loop : orderedLoop (esize := l.bits) l.lanes cmpEq isUnsigned a b (e1, e2, seed, mark) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, seed, mark)
        (orderedBody (esize := l.bits) cmpEq isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (orderedBody (esize := l.bits) cmpEq isUnsigned a b)
    (orderedStep l cmpEq isUnsigned a b) (e1, e2, seed, mark) s
    (fun i hi st => orderedBody_run l cmpEq isUnsigned a b i hi st s)
  unfold orderedWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : OrderedAcc l.bits w) => a.2.2.1)
    (fun st i => orderedStep l cmpEq isUnsigned a b i st)
    (fun r i => VectorLanes.insert r i l.bits (orderedLane l cmpEq isUnsigned a b i))
    (by intros; rfl) (e1, e2, seed, mark)
  rw [proj, shape_fold_packed]

private noncomputable def orderedPhases {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$> (V_read n.val w))) : SailM (BitVec w))
  let b ← ((do ((Sail.BitVec.castWidth) <$> (V_read m.val w))) : SailM (BitVec w))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4047)
    (Sail.Int.toNatChecked (w : Int))))) : SailM (BitVec w))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4048) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4049) ())) : SailM Int)
  let mark ← ((do (undefined_bool_at (← PreSail.occLabel 4050) ())) : SailM Bool)
  orderedWrite l cmpEq isUnsigned d a b (e1, e2, result, mark)

theorem orderedShapeModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {w : Nat} (l : Shape w) (cmpEq isUnsigned : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (orderedShapeModel l cmpEq isUnsigned d n m)
      [4047, 4048, 4049, 4050] d (orderedShapeValue l cmpEq isUnsigned n m) := by
  change VectorResult.ResultEquation (orderedPhases l cmpEq isUnsigned d n m)
    [4047, 4048, 4049, 4050] d (orderedShapeValue l cmpEq isUnsigned n m)
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [orderedPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [orderedPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run n w l.legal, readV_run m w l.legal, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      Sail.BitVec.castWidth_eq, orderedWrite_run, orderedShapeValue, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil]

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
