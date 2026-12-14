/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves

/-!
# `FormsStep` kernel for `VectorArithmetic` disparate widening ops (D934 / D937)

Proves `addSubLongModel_run`, `addSubWideModel_run`, and `absDiffLongModel_run` once for all
12 forms (`Saddl`, `Ssubl`, `Uaddl`, `Usubl`, `Saddw`, `Ssubw`, `Uaddw`, `Usubw`, `Sabal`,
`Sabdl`, `Uabal`, `Uabdl`).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparateKernel

def readPart (high : Bool) (n : Fin 32) (r : Regs) : BitVec 64 :=
  if high then VectorHalves.hi (SimdReg.readV n 128 r) else SimdReg.readV n 64 r

def widenLayout : Layout false → Layout true
  | .byte false => .half true
  | .half false => .word true
  | .word false => .doubleword

theorem widenLayout_bits (l : Layout false) : (widenLayout l).bits = 2 * l.bits := by
  cases l <;> rfl

theorem widenLayout_lanes (l : Layout false) : (widenLayout l).lanes = l.lanes := by
  cases l <;> rfl

theorem widenInBounds (l : Layout false) (i : Nat) (hi : i < l.lanes) :
    (i + 1) * (2 * l.bits) ≤ 128 := by
  cases l <;> simp [Layout.bits, Layout.lanes, Layout.pairs, dataSize] at hi ⊢ <;> omega

theorem widenWidthPos (l : Layout false) : 0 < 2 * l.bits := by
  cases l <;> decide

private theorem legal64 : SimdReg.Width 64 := (Shape.vector (.byte false)).legal
private theorem legal128 : SimdReg.Width 128 := (Shape.vector .doubleword).legal

private theorem readV_run_128 (n : Fin 32) (s : State) :
    V_read n.val (Sail.Int.toNatChecked (2 * ((64 : Nat) : Int))) s =
      .ok (Sail.BitVec.castWidth (SimdReg.readV n 128 s.regs)) s :=
  readV_run n 128 legal128 s

theorem readPart_run (high : Bool) (n : Fin 32) (s : State) :
    Vpart_read n.val (if high then (1 : Int) else 0) 64 s = .ok (readPart high n s.regs) s := by
  have hbounds : (((n.val : Int) ≥b 0) && ((n.val : Int) ≤b 31)) = true := by
    have := n.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  cases high
  · simp only [Vpart_read, readPart, Bool.false_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert,
      bind, EStateM.bind, Functor.map, EStateM.map, pure, EStateM.pure,
      readV_run n 64 legal64, Sail.BitVec.castWidth_eq, hbounds,
      show ((0 : Int) == 0) = true by decide, show ((64 : Nat) <b 128) = true by decide,
      show (((((64 == 8) || (64 == 16)) || (64 == 32)) || (64 == 64)) || (64 == 128)) = true
        by decide, Bool.true_or]
  · simp only [Vpart_read, readPart, Bool.false_eq_true, ↓reduceIte, ArmFull.assert, PreSail.assert,
      bind, EStateM.bind, pure, EStateM.pure, readV_run n 128 legal128,
      Sail.BitVec.castWidth_eq, hbounds, VectorHalves.hi,
      show ((1 : Int) == 0) = false by decide, show ((1 : Int) == 1) = true by decide,
      show ((64 == 32) || (64 == 64)) = true by decide, Bool.false_or]
    rfl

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

private theorem fold_widen_indep
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    (l : Layout false) (f : Nat → BitVec (2 * l.bits)) (seed : BitVec 128) :
    (List.range' 0 l.lanes).foldl
      (fun r i => VectorLanes.insert r i (2 * l.bits) (f i)) seed =
    (List.range' 0 l.lanes).foldl
      (fun r i => VectorLanes.insert r i (2 * l.bits) (f i)) 0 := by
  cases l
  · exact (shape_fold_packed (Shape.vector (.half true)) f seed).trans
      (shape_fold_packed (Shape.vector (.half true)) f 0).symm
  · exact (shape_fold_packed (Shape.vector (.word true)) f seed).trans
      (shape_fold_packed (Shape.vector (.word true)) f 0).symm
  · exact (shape_fold_packed (Shape.vector .doubleword) f seed).trans
      (shape_fold_packed (Shape.vector .doubleword) f 0).symm

/-! ## 1. `add_sub_long` (`Saddl`, `Ssubl`, `Uaddl`, `Usubl`; 4 forms) -/

def addLongLane (l : Layout false) (subOp isUnsigned : Bool) (a b : BitVec 64) (i : Nat) :
    BitVec (2 * l.bits) :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  lowBits (2 * l.bits) (if subOp then x - y else x + y)

def addLongValue (l : Layout false) (subOp isUnsigned high : Bool) (n m : Fin 32) (r : Regs) :
    BitVec 128 :=
  (List.range' 0 l.lanes).foldl
    (fun out i => VectorLanes.insert out i (2 * l.bits)
      (addLongLane l subOp isUnsigned (readPart high n r) (readPart high m r) i)) 0

def addLongModel (l : Layout false) (subOp isUnsigned high : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
    d.val 64 l.lanes l.bits m.val n.val (if high then 1 else 0) subOp isUnsigned

private abbrev WidenAcc := Int × Int × BitVec 128 × Int

private noncomputable def addLongBody {esize : Nat} (subOp isUnsigned : Bool) (a b : BitVec 64)
    (e : Int) (acc : WidenAcc) : SailM (ForInStep WidenAcc) := do
  let (element1, element2, result, sum) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
    let element1 : Int := (w__1 : Int)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
    let element2 : Int := (w__3 : Int)
    let sum : Int := if (subOp : Bool) then (element1 -i element2) else (element1 +i element2)
    let w__4 ← ((do (Elem_set result e (Sail.Int.toNatChecked (2 *i esize))
      (Sail.BitVec.castWidth (integer_subrange sum ((2 *i esize) -i 1) 0)))) :
        SailM (BitVec 128))
    let result := (w__4 : BitVec 128)
    pure (element1, element2, result, sum)
  pure (.yield next)

private def addLongStep (l : Layout false) (subOp isUnsigned : Bool) (a b : BitVec 64) (i : Nat)
    (st : WidenAcc) : WidenAcc :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  (x, y, VectorLanes.insert st.2.2.1 i (2 * l.bits) (addLongLane l subOp isUnsigned a b i),
    if subOp then x - y else x + y)

private theorem element_run_2x {w : Nat} (r : BitVec w) (i : Nat) (l : Layout false)
    (h : (i + 1) * (2 * l.bits) ≤ w) (s : State) :
    Elem_read r i (Sail.Int.toNatChecked (2 * (l.bits : Int))) s =
      .ok (Sail.BitVec.castWidth (VectorLanes.element r i (2 * l.bits))) s := by
  cases l <;> exact element_run r i _ h s

private theorem insert_run_2x {w : Nat} (r : BitVec w) (i : Nat) (l : Layout false)
    (v : BitVec (Sail.Int.toNatChecked (2 * (l.bits : Int))))
    (h : (i + 1) * (2 * l.bits) ≤ w) (s : State) :
    Elem_set r i (Sail.Int.toNatChecked (2 * (l.bits : Int))) v s =
      .ok (VectorLanes.insert r i (2 * l.bits) (Sail.BitVec.castWidth v)) s := by
  cases l <;> exact insert_run r i _ v h s

private theorem addLongBody_run (l : Layout false) (subOp isUnsigned : Bool) (a b : BitVec 64)
    (i : Nat) (hi : i < l.lanes) (st : WidenAcc) (s : State) :
    addLongBody (esize := l.bits) subOp isUnsigned a b i st s =
      .ok (.yield (addLongStep l subOp isUnsigned a b i st)) s := by
  have in64 := l.srcBound i hi
  have in128 := widenInBounds l i hi
  simp only [addLongBody, addLongStep, addLongLane, lowBits,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run a i l.bits in64,
    element_run b i l.bits in64, extendedLane_run l.width_pos,
    insert_run_2x st.2.2.1 i l _ in128, Sail.BitVec.castWidth_eq, pure, EStateM.pure]
  cases l <;> rfl

private noncomputable def addLongLoop {esize : Nat} (elements : Int) (subOp isUnsigned : Bool)
    (a b : BitVec 64) (initial : WidenAcc) : SailM WidenAcc :=
  let (element1, element2, result, sum) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result, sum)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result, sum) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) :
            SailM (BitVec esize))
          let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
          let element1 : Int := (w__1 : Int)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
          let element2 : Int := (w__3 : Int)
          let sum : Int :=
            if (subOp : Bool) then (element1 -i element2) else (element1 +i element2)
          let w__4 ← ((do (Elem_set result e (Sail.Int.toNatChecked (2 *i esize))
            (Sail.BitVec.castWidth (integer_subrange sum ((2 *i esize) -i 1) 0)))) :
              SailM (BitVec 128))
          let result := (w__4 : BitVec 128)
          pure (element1, element2, result, sum)
      pure loop_vars)) : SailM (Int × Int × BitVec 128 × Int))

private noncomputable def addLongWrite (l : Layout false) (subOp isUnsigned : Bool) (d : Fin 32)
    (a b : BitVec 64) (initial : WidenAcc) : SailM Unit := do
  let final ← addLongLoop (esize := l.bits) l.lanes subOp isUnsigned a b initial
  V_set d.val (Sail.Int.toNatChecked (2 *i (64 : Nat))) (Sail.BitVec.castWidth final.2.2.1)

private theorem addLongWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    (l : Layout false) (subOp isUnsigned : Bool) (d : Fin 32) (a b : BitVec 64)
    (e1 e2 : Int) (seed : BitVec 128) (sm : Int) (s : State) :
    addLongWrite l subOp isUnsigned d a b (e1, e2, seed, sm) s =
      V_set d.val 128 ((List.range' 0 l.lanes).foldl
        (fun out i => VectorLanes.insert out i (2 * l.bits) (addLongLane l subOp isUnsigned a b i))
        0) s := by
  have loop : addLongLoop (esize := l.bits) l.lanes subOp isUnsigned a b (e1, e2, seed, sm) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, seed, sm)
        (addLongBody (esize := l.bits) subOp isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (addLongBody (esize := l.bits) subOp isUnsigned a b)
    (addLongStep l subOp isUnsigned a b) (e1, e2, seed, sm) s
    (fun i hi st => addLongBody_run l subOp isUnsigned a b i hi st s)
  unfold addLongWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : WidenAcc) => a.2.2.1)
    (fun st i => addLongStep l subOp isUnsigned a b i st)
    (fun r i => VectorLanes.insert r i (2 * l.bits) (addLongLane l subOp isUnsigned a b i))
    (by intros; rfl) (e1, e2, seed, sm)
  rw [proj, fold_widen_indep l (addLongLane l subOp isUnsigned a b) seed]
  rfl

private noncomputable def addLongPhases (l : Layout false) (subOp isUnsigned high : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$>
    (Vpart_read n.val (if high then (1 : Int) else 0) 64))) : SailM (BitVec 64))
  let b ← ((do ((Sail.BitVec.castWidth) <$>
    (Vpart_read m.val (if high then (1 : Int) else 0) 64))) : SailM (BitVec 64))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4752)
    (Sail.Int.toNatChecked (2 *i (64 : Nat)))))) : SailM (BitVec 128))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4753) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4754) ())) : SailM Int)
  let sm ← ((do (undefined_int_at (← PreSail.occLabel 4755) ())) : SailM Int)
  addLongWrite l subOp isUnsigned d a b (e1, e2, result, sm)

theorem addLongModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    (l : Layout false) (subOp isUnsigned high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (addLongModel l subOp isUnsigned high d n m)
      [4752, 4753, 4754, 4755] d (addLongValue l subOp isUnsigned high n m) := by
  have phases : addLongModel l subOp isUnsigned high d n m =
      addLongPhases l subOp isUnsigned high d n m := by
    cases high <;> rfl
  rw [phases]
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [addLongPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [addLongPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readPart_run high n, readPart_run high m, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      addLongWrite_run, addLongValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

/-! ## 2. `add_sub_wide` (`Saddw`, `Ssubw`, `Uaddw`, `Usubw`; 4 forms) -/

def addWideLane (l : Layout false) (subOp isUnsigned : Bool) (a : BitVec 128) (b : BitVec 64)
    (i : Nat) : BitVec (2 * l.bits) :=
  let x := extendedLane isUnsigned (VectorLanes.element a i (2 * l.bits))
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  lowBits (2 * l.bits) (if subOp then x - y else x + y)

def addWideValue (l : Layout false) (subOp isUnsigned high : Bool) (n m : Fin 32) (r : Regs) :
    BitVec 128 :=
  (List.range' 0 l.lanes).foldl
    (fun out i => VectorLanes.insert out i (2 * l.bits)
      (addWideLane l subOp isUnsigned (SimdReg.readV n 128 r) (readPart high m r) i)) 0

def addWideModel (l : Layout false) (subOp isUnsigned high : Bool) (d n m : Fin 32) : SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
    d.val 64 l.lanes l.bits m.val n.val (if high then 1 else 0) subOp isUnsigned

private noncomputable def addWideBody {esize : Nat} (subOp isUnsigned : Bool) (a : BitVec 128)
    (b : BitVec 64) (e : Int) (acc : WidenAcc) : SailM (ForInStep WidenAcc) := do
  let (element1, element2, result, sum) := acc
  let next ← do
    let w__0 ← ((do ((Sail.BitVec.castWidth) <$>
      (Elem_read a e (Sail.Int.toNatChecked (2 *i esize))))) : SailM (BitVec (2 * esize)))
    let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
    let element1 : Int := (w__1 : Int)
    let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
    let element2 : Int := (w__3 : Int)
    let sum : Int := if (subOp : Bool) then (element1 -i element2) else (element1 +i element2)
    let w__4 ← ((do (Elem_set result e (Sail.Int.toNatChecked (2 *i esize))
      (Sail.BitVec.castWidth (integer_subrange sum ((2 *i esize) -i 1) 0)))) :
        SailM (BitVec 128))
    let result := (w__4 : BitVec 128)
    pure (element1, element2, result, sum)
  pure (.yield next)

private def addWideStep (l : Layout false) (subOp isUnsigned : Bool) (a : BitVec 128)
    (b : BitVec 64) (i : Nat) (st : WidenAcc) : WidenAcc :=
  let x := extendedLane isUnsigned (VectorLanes.element a i (2 * l.bits))
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  (x, y, VectorLanes.insert st.2.2.1 i (2 * l.bits) (addWideLane l subOp isUnsigned a b i),
    if subOp then x - y else x + y)

private theorem addWideBody_run (l : Layout false) (subOp isUnsigned : Bool) (a : BitVec 128)
    (b : BitVec 64) (i : Nat) (hi : i < l.lanes) (st : WidenAcc) (s : State) :
    addWideBody (esize := l.bits) subOp isUnsigned a b i st s =
      .ok (.yield (addWideStep l subOp isUnsigned a b i st)) s := by
  have in64 := l.srcBound i hi
  have in128 := widenInBounds l i hi
  simp only [addWideBody, addWideStep, addWideLane, lowBits,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run_2x a i l in128,
    element_run b i l.bits in64, Sail.BitVec.castWidth_eq,
    extendedLane_run (widenWidthPos l), extendedLane_run l.width_pos,
    insert_run_2x st.2.2.1 i l _ in128, pure, EStateM.pure]
  cases l <;> rfl

private noncomputable def addWideLoop {esize : Nat} (elements : Int) (subOp isUnsigned : Bool)
    (a : BitVec 128) (b : BitVec 64) (initial : WidenAcc) : SailM WidenAcc :=
  let (element1, element2, result, sum) := initial
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Int := (elements -i 1)
    (do
      let mut loop_vars := (element1, element2, result, sum)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (element1, element2, result, sum) := loop_vars
        loop_vars ← do
          let w__0 ← ((do ((Sail.BitVec.castWidth) <$>
            (Elem_read a e (Sail.Int.toNatChecked (2 *i esize))))) : SailM (BitVec (2 * esize)))
          let w__1 ← ((do (asl_Int w__0 isUnsigned)) : SailM Int)
          let element1 : Int := (w__1 : Int)
          let w__2 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) :
            SailM (BitVec esize))
          let w__3 ← ((do (asl_Int w__2 isUnsigned)) : SailM Int)
          let element2 : Int := (w__3 : Int)
          let sum : Int :=
            if (subOp : Bool) then (element1 -i element2) else (element1 +i element2)
          let w__4 ← ((do (Elem_set result e (Sail.Int.toNatChecked (2 *i esize))
            (Sail.BitVec.castWidth (integer_subrange sum ((2 *i esize) -i 1) 0)))) :
              SailM (BitVec 128))
          let result := (w__4 : BitVec 128)
          pure (element1, element2, result, sum)
      pure loop_vars)) : SailM (Int × Int × BitVec 128 × Int))

private noncomputable def addWideWrite (l : Layout false) (subOp isUnsigned : Bool) (d : Fin 32)
    (a : BitVec 128) (b : BitVec 64) (initial : WidenAcc) : SailM Unit := do
  let final ← addWideLoop (esize := l.bits) l.lanes subOp isUnsigned a b initial
  V_set d.val (Sail.Int.toNatChecked (2 *i (64 : Nat))) (Sail.BitVec.castWidth final.2.2.1)

private theorem addWideWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    (l : Layout false) (subOp isUnsigned : Bool) (d : Fin 32) (a : BitVec 128) (b : BitVec 64)
    (e1 e2 : Int) (seed : BitVec 128) (sm : Int) (s : State) :
    addWideWrite l subOp isUnsigned d a b (e1, e2, seed, sm) s =
      V_set d.val 128 ((List.range' 0 l.lanes).foldl
        (fun out i => VectorLanes.insert out i (2 * l.bits) (addWideLane l subOp isUnsigned a b i))
        0) s := by
  have loop : addWideLoop (esize := l.bits) l.lanes subOp isUnsigned a b (e1, e2, seed, sm) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (e1, e2, seed, sm)
        (addWideBody (esize := l.bits) subOp isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (addWideBody (esize := l.bits) subOp isUnsigned a b)
    (addWideStep l subOp isUnsigned a b) (e1, e2, seed, sm) s
    (fun i hi st => addWideBody_run l subOp isUnsigned a b i hi st s)
  unfold addWideWrite
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes) (fun (a : WidenAcc) => a.2.2.1)
    (fun st i => addWideStep l subOp isUnsigned a b i st)
    (fun r i => VectorLanes.insert r i (2 * l.bits) (addWideLane l subOp isUnsigned a b i))
    (by intros; rfl) (e1, e2, seed, sm)
  rw [proj, fold_widen_indep l (addWideLane l subOp isUnsigned a b) seed]
  rfl

private noncomputable def addWidePhases (l : Layout false) (subOp isUnsigned high : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$>
    (V_read n.val (Sail.Int.toNatChecked (2 *i (64 : Nat)))))) : SailM (BitVec 128))
  let b ← ((do ((Sail.BitVec.castWidth) <$>
    (Vpart_read m.val (if high then (1 : Int) else 0) 64))) : SailM (BitVec 64))
  let result ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4756)
    (Sail.Int.toNatChecked (2 *i (64 : Nat)))))) : SailM (BitVec 128))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4757) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4758) ())) : SailM Int)
  let sm ← ((do (undefined_int_at (← PreSail.occLabel 4759) ())) : SailM Int)
  addWideWrite l subOp isUnsigned d a b (e1, e2, result, sm)

theorem addWideModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    (l : Layout false) (subOp isUnsigned high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (addWideModel l subOp isUnsigned high d n m)
      [4756, 4757, 4758, 4759] d (addWideValue l subOp isUnsigned high n m) := by
  have phases : addWideModel l subOp isUnsigned high d n m =
      addWidePhases l subOp isUnsigned high d n m := by
    cases high <;> rfl
  rw [phases]
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [addWidePhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [addWidePhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
      Functor.map, EStateM.map, readV_run_128 n, readPart_run high m, occLabel_run,
      PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
      addWideWrite_run, addWideValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
    rfl

/-! ## 3. `disparate_diff` (`Sabal`, `Sabdl`, `Uabal`, `Uabdl`; 4 forms) -/

def absDiffLongDiff (l : Layout false) (isUnsigned : Bool) (a b : BitVec 64) (i : Nat) :
    BitVec (2 * l.bits) :=
  lowBits (2 * l.bits) (Int.natAbs
    (extendedLane isUnsigned (VectorLanes.element a i l.bits) -
      extendedLane isUnsigned (VectorLanes.element b i l.bits)))

def absDiffLongUpdate (l : Layout false) (isUnsigned : Bool) (a b : BitVec 64) (r : BitVec 128)
    (i : Nat) : BitVec 128 :=
  VectorLanes.insert r i (2 * l.bits)
    (VectorLanes.element r i (2 * l.bits) + absDiffLongDiff l isUnsigned a b i)

def absDiffLongResult (l : Layout false) (isUnsigned : Bool) (a b : BitVec 64)
    (seed : BitVec 128) : BitVec 128 :=
  (List.range' 0 l.lanes).foldl (absDiffLongUpdate l isUnsigned a b) seed

def absDiffLongValue (l : Layout false) (accumulate isUnsigned high : Bool) (d n m : Fin 32)
    (r : Regs) : BitVec 128 :=
  absDiffLongResult l isUnsigned (readPart high n r) (readPart high m r)
    (if accumulate then SimdReg.readV d 128 r else 0)

def absDiffLongModel (l : Layout false) (accumulate isUnsigned high : Bool) (d n m : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_binary_disparate_diff
    accumulate d.val 64 l.lanes l.bits m.val n.val (if high then 1 else 0) isUnsigned

private abbrev DiffLongAcc (esize : Nat) := BitVec (2 * esize) × Int × Int × BitVec 128

private noncomputable def absDiffLongBody {esize : Nat} (isUnsigned : Bool) (a b : BitVec 64)
    (e : Int) (acc : DiffLongAcc esize) : SailM (ForInStep (DiffLongAcc esize)) := do
  let (absdiff, element1, element2, result) := acc
  let next ← do
    let w__1 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read a e esize))) : SailM (BitVec esize))
    let w__2 ← ((do (asl_Int w__1 isUnsigned)) : SailM Int)
    let element1 : Int := (w__2 : Int)
    let w__3 ← ((do ((Sail.BitVec.castWidth) <$> (Elem_read b e esize))) : SailM (BitVec esize))
    let w__4 ← ((do (asl_Int w__3 isUnsigned)) : SailM Int)
    let element2 : Int := (w__4 : Int)
    let absdiff : BitVec (2 * esize) :=
      Sail.BitVec.castWidth (integer_subrange (Int.natAbs (element1 -i element2))
        ((2 *i esize) -i 1) 0)
    let w__5 ← ((do ((Sail.BitVec.castWidth) <$>
      (Elem_read result e (Sail.Int.toNatChecked (2 *i esize))))) : SailM (BitVec (2 * esize)))
    let w__6 ← ((do (Elem_set result e (Sail.Int.toNatChecked (2 *i esize))
      (Sail.BitVec.castWidth (w__5 + absdiff)))) : SailM (BitVec 128))
    let result := (w__6 : BitVec 128)
    pure (absdiff, element1, element2, result)
  pure (.yield next)

private def absDiffLongStep (l : Layout false) (isUnsigned : Bool) (a b : BitVec 64) (i : Nat)
    (st : DiffLongAcc l.bits) : DiffLongAcc l.bits :=
  let x := extendedLane isUnsigned (VectorLanes.element a i l.bits)
  let y := extendedLane isUnsigned (VectorLanes.element b i l.bits)
  (absDiffLongDiff l isUnsigned a b i, x, y, absDiffLongUpdate l isUnsigned a b st.2.2.2 i)

private theorem absDiffLongBody_run (l : Layout false) (isUnsigned : Bool) (a b : BitVec 64)
    (i : Nat) (hi : i < l.lanes) (st : DiffLongAcc l.bits) (s : State) :
    absDiffLongBody (esize := l.bits) isUnsigned a b i st s =
      .ok (.yield (absDiffLongStep l isUnsigned a b i st)) s := by
  have in64 := l.srcBound i hi
  have in128 := widenInBounds l i hi
  simp only [absDiffLongBody, absDiffLongStep, absDiffLongUpdate, absDiffLongDiff, lowBits,
    bind, EStateM.bind, Functor.map, EStateM.map, element_run a i l.bits in64,
    element_run b i l.bits in64, element_run_2x st.2.2.2 i l in128,
    extendedLane_run l.width_pos, insert_run_2x st.2.2.2 i l _ in128,
    Sail.BitVec.castWidth_eq, pure, EStateM.pure]
  cases l <;> rfl

private noncomputable def absDiffLongLoop {esize : Nat} (elements : Int) (isUnsigned : Bool)
    (a b : BitVec 64) (initial : DiffLongAcc esize) : SailM (DiffLongAcc esize) :=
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
          let absdiff : BitVec (2 * esize) :=
            Sail.BitVec.castWidth (integer_subrange (Int.natAbs (element1 -i element2))
              ((2 *i esize) -i 1) 0)
          let w__5 ← ((do ((Sail.BitVec.castWidth) <$>
            (Elem_read result e (Sail.Int.toNatChecked (2 *i esize))))) :
              SailM (BitVec (2 * esize)))
          let w__6 ← ((do (Elem_set result e (Sail.Int.toNatChecked (2 *i esize))
            (Sail.BitVec.castWidth (w__5 + absdiff)))) : SailM (BitVec 128))
          let result := (w__6 : BitVec 128)
          pure (absdiff, element1, element2, result)
      pure loop_vars)) : SailM (BitVec (2 * esize) × Int × Int × BitVec 128))

private noncomputable def absDiffLongWrite (l : Layout false) (isUnsigned : Bool) (d : Fin 32)
    (a b : BitVec 64) (initial : DiffLongAcc l.bits) : SailM Unit := do
  let final ← absDiffLongLoop (esize := l.bits) l.lanes isUnsigned a b initial
  V_set d.val (Sail.Int.toNatChecked (2 *i (64 : Nat))) (Sail.BitVec.castWidth final.2.2.2)

private theorem absDiffLongWrite_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (l : Layout false) (isUnsigned : Bool) (d : Fin 32) (a b : BitVec 64)
    (ad : BitVec (2 * l.bits)) (e1 e2 : Int) (seed : BitVec 128) (s : State) :
    absDiffLongWrite l isUnsigned d a b (ad, e1, e2, seed) s =
      V_set d.val 128 (absDiffLongResult l isUnsigned a b seed) s := by
  have loop : absDiffLongLoop (esize := l.bits) l.lanes isUnsigned a b (ad, e1, e2, seed) =
      EStateM.bind (forIn (m := SailM) (RangeFold.bounds l.lanes) (ad, e1, e2, seed)
        (absDiffLongBody (esize := l.bits) isUnsigned a b)) (fun v => pure v) := rfl
  have run := rangeFold_run l.lanes (absDiffLongBody (esize := l.bits) isUnsigned a b)
    (absDiffLongStep l isUnsigned a b) (ad, e1, e2, seed) s
    (fun i hi st => absDiffLongBody_run l isUnsigned a b i hi st s)
  unfold absDiffLongWrite absDiffLongResult
  simp only [loop, bind, EStateM.bind, run, pure, EStateM.pure, Sail.BitVec.castWidth_eq]
  have proj := fold_project (List.range' 0 l.lanes)
    (fun (a : DiffLongAcc l.bits) => a.2.2.2)
    (fun st i => absDiffLongStep l isUnsigned a b i st)
    (absDiffLongUpdate l isUnsigned a b)
    (by intros; rfl) (ad, e1, e2, seed)
  rw [proj]
  rfl

private noncomputable def absDiffLongPhases (l : Layout false) (accumulate isUnsigned high : Bool)
    (d n m : Fin 32) : SailM Unit := do
  CheckFPAdvSIMDEnabled64 ()
  let a ← ((do ((Sail.BitVec.castWidth) <$>
    (Vpart_read n.val (if high then (1 : Int) else 0) 64))) : SailM (BitVec 64))
  let b ← ((do ((Sail.BitVec.castWidth) <$>
    (Vpart_read m.val (if high then (1 : Int) else 0) 64))) : SailM (BitVec 64))
  let e1 ← ((do (undefined_int_at (← PreSail.occLabel 4745) ())) : SailM Int)
  let e2 ← ((do (undefined_int_at (← PreSail.occLabel 4746) ())) : SailM Int)
  let ad ← ((do ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← PreSail.occLabel 4747)
    (Sail.Int.toNatChecked (2 *i (l.bits : Int)))))) : SailM (BitVec (2 * l.bits)))
  let result ← ((do
    if (accumulate : Bool) then
      (do ((Sail.BitVec.castWidth) <$> (V_read d.val (Sail.Int.toNatChecked (2 *i (64 : Nat))))))
    else (pure (Sail.BitVec.castWidth
      (Zeros (n := Sail.Int.toNatChecked (2 *i (64 : Nat))))))) : SailM (BitVec 128))
  absDiffLongWrite l isUnsigned d a b (ad, e1, e2, result)

theorem absDiffLongModel_run
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (l : Layout false) (accumulate isUnsigned high : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation (absDiffLongModel l accumulate isUnsigned high d n m)
      [4745, 4746, 4747] d (absDiffLongValue l accumulate isUnsigned high d n m) := by
  have phases : absDiffLongModel l accumulate isUnsigned high d n m =
      absDiffLongPhases l accumulate isUnsigned high d n m := by
    cases high <;> rfl
  rw [phases]
  intro s
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp only [absDiffLongPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    cases accumulate <;>
      simp only [absDiffLongPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked,
        Functor.map, EStateM.map, readV_run_128 d, readPart_run high n, readPart_run high m,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at, PreSail.chooseAt,
        get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, Sail.BitVec.castWidth_eq,
        absDiffLongWrite_run, absDiffLongValue, BtiStep.bumpsState, List.foldl_cons,
        List.foldl_nil, Bool.false_eq_true, ↓reduceIte, Zeros] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparateKernel
