/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` long-reduce & widen-pair (6 forms, ported; D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.BitLaneFold
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact (Shape.vector (.byte false)).legal
  · exact (Shape.vector .doubleword).legal


def extendedLane {n : Nat} (unsigned : Bool) (x : BitVec n) : Int :=
  if unsigned then (x.toNat : Int) else x.toInt

def wideSumStep {wide : Bool} (l : Layout wide) (unsigned : Bool)
    (operand : BitVec (dataSize wide)) (i : Nat) (sum : Int) : Int :=
  sum + extendedLane unsigned (element operand i l.bits)

def wideSum {wide : Bool} (l : Layout wide) (unsigned : Bool)
    (operand : BitVec (dataSize wide)) : Int :=
  (List.range' 1 (l.lanes - 1)).foldl (fun sum i => wideSumStep l unsigned operand i sum)
    (extendedLane unsigned (element operand 0 l.bits))

def longReduceValue {wide : Bool} (l : Layout wide) (unsigned : Bool) (n : Fin 32)
    (r : Regs) : BitVec (2 * l.bits) :=
  lowBits (2 * l.bits) (wideSum l unsigned (readV n (dataSize wide) r))

noncomputable def longReduceModel {wide : Bool} (l : Layout wide) (unsigned : Bool) (d n : Fin 32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_reduce_add_long d.val (dataSize wide) l.lanes l.bits n.val unsigned



theorem extendedLane_run {n : Nat} (pos : 0 < n) (unsigned : Bool) (x : BitVec n) (s : State) :
    asl_Int x unsigned s = .ok (extendedLane unsigned x) s := by
  cases unsigned <;>
    simp [asl_Int, extendedLane, bind, EStateM.bind, pure, EStateM.pure, ArmFull.assert,
      PreSail.assert, Sail.BitVec.length, pos] <;> rfl

theorem widenedWidth {wide : Bool} (l : Layout wide) : SimdReg.Width (2 * l.bits) := by
  cases l <;> simp [SimdReg.Width, Layout.bits]

theorem pairLaneCount_pos {wide : Bool} (l : Layout wide) : 0 < l.lanes := by
  cases l
  case doubleword => decide
  all_goals cases wide <;> decide

private noncomputable def sumBody {w esize : Nat} (is_unsigned : Bool)
    (operand : BitVec w) (i sum : Int) : SailM (ForInStep Int) := do
  let x ← Sail.BitVec.castWidth (m := esize) <$> Elem_read operand i esize
  let v ← asl_Int x is_unsigned
  pure (.yield (sum +i v))

private theorem sumBody_run {wide : Bool} (l : Layout wide) (unsigned : Bool)
    (operand : BitVec (dataSize wide)) (i : Nat) (hi : i < l.lanes) (sum : Int) (s : State) :
    sumBody (esize := l.bits) unsigned operand i sum s =
      .ok (.yield (wideSumStep l unsigned operand i sum)) s := by
  simp only [sumBody, wideSumStep, bind, EStateM.bind, Functor.map, EStateM.map,
    element_run operand i l.bits (l.srcBound i hi), Sail.BitVec.castWidth_eq,
    extendedLane_run l.width_pos, pure, EStateM.pure] <;> rfl

private noncomputable def sumLoop {w : Nat} (elements : Int) (esize : Nat) (is_unsigned : Bool)
    (operand : BitVec w) (sum : Int) : SailM Int :=
  (( do
      let loop_e_lower : Nat := 1
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := sum
        for e in [loop_e_lower:loop_e_upper:1]i do
          let sum := loop_vars
          loop_vars ← do
            let w__1 ← (( do ((Sail.BitVec.castWidth ) <$> (Elem_read operand e esize)) ) : SailM
              (BitVec esize) )
            let w__2 ← (( do (asl_Int w__1 is_unsigned) ) : SailM Int )
            let sum : Int := ((sum +i w__2) : Int)
            (pure (sum))
        (pure loop_vars)) ) : SailM Int )

private theorem sumLoop_run {wide : Bool} (l : Layout wide) (unsigned : Bool)
    (operand : BitVec (dataSize wide)) (sum : Int) (s : State) :
    sumLoop l.lanes l.bits unsigned operand sum s =
      .ok ((List.range' 1 (l.lanes - 1)).foldl (fun v i => wideSumStep l unsigned operand i v)
          sum) s := by
  have count := pairLaneCount_pos l
  have same : RangeFold.boundsFrom 1 (l.lanes - 1) =
      ({ start := 1, stop := (l.lanes : Int) - 1, step := 1 } : IntRange) := by
    unfold RangeFold.boundsFrom
    congr 1
    omega
  change EStateM.bind (forIn (m := SailM)
    ({ start := 1, stop := (l.lanes : Int) - 1, step := 1 } : IntRange)
    sum (sumBody (esize := l.bits) unsigned operand)) (fun v => pure v) s = _
  rw [← same]
  have h := v10RangeFoldFrom 1 (l.lanes - 1) (sumBody (esize := l.bits) unsigned operand)
    (wideSumStep l unsigned operand)
    (fun i _ hi v t => sumBody_run l unsigned operand i (by omega) v t) sum s
  simp only [EStateM.bind, h, pure, EStateM.pure]


private noncomputable def longPhases {wide : Bool} (l : Layout wide) (unsigned : Bool) (d n : Fin
    32) :
    SailM Unit := do
  let datasize := dataSize wide
  CheckFPAdvSIMDEnabled64 ()
  let operand ← Sail.BitVec.castWidth (m := datasize) <$> V_read n.val datasize
  let first ← Sail.BitVec.castWidth (m := l.bits) <$> Elem_read operand 0 l.bits
  let initial ← asl_Int first unsigned
  let sum ← sumLoop l.lanes l.bits unsigned operand initial
  V_set d.val (Sail.Int.toNatChecked ((2 : Int) * (l.bits : Int)))
    (Sail.BitVec.castWidth (integer_subrange sum (2 * (l.bits : Int) - 1) 0))

theorem longReduceModel_run {wide : Bool} (l : Layout wide) (unsigned : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (longReduceModel l unsigned d n) [] d (longReduceValue l unsigned
        n) := by
  intro s
  have phases : longReduceModel l unsigned d n = longPhases l unsigned d n := rfl
  rw [phases]
  have read (t : State) := readV_run n (dataSize wide) (dataSize_legal wide) t
  have first (v : BitVec (dataSize wide)) (t : State) :
      Elem_read v 0 l.bits t = .ok (element v 0 l.bits) t :=
    element_run v 0 l.bits (l.srcBound 0 (pairLaneCount_pos l)) t
  have length : Sail.Int.toNatChecked ((2 : Int) * (l.bits : Int)) = 2 * l.bits := by
    cases l <;> rfl
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [longPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    simp only [longPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
      EStateM.map, read, first, Sail.BitVec.castWidth_eq, extendedLane_run l.width_pos,
      sumLoop_run, length, longReduceValue, wideSum, lowBits, Int.natCast_mul, BtiStep.bumpsState,
      List.foldl_nil] <;> rfl



def widenInput {wide : Bool} (l : Layout wide) (unsigned : Bool)
    (operand : BitVec (dataSize wide)) (i : Nat) (high : Bool) : Int :=
  extendedLane unsigned (element operand (2 * i + high.toNat) l.bits)

def widenLane {wide : Bool} (l : Layout wide) (unsigned : Bool)
    (operand : BitVec (dataSize wide)) (i : Nat) : BitVec (2 * l.bits) :=
  lowBits (2 * l.bits) (widenInput l unsigned operand i false + widenInput l unsigned operand i
      true)

def updatePair {wide : Bool} (l : Layout wide) (acc unsigned : Bool)
    (operand result : BitVec (dataSize wide)) (i : Nat) : BitVec (dataSize wide) :=
  let sum := widenLane l unsigned operand i
  let written := if acc then element result i (2 * l.bits) + sum else sum
  insert result i (2 * l.bits) written

def widenFold {wide : Bool} (l : Layout wide) (acc unsigned : Bool)
    (operand seed : BitVec (dataSize wide)) : BitVec (dataSize wide) :=
  (List.range' 0 l.pairs).foldl (updatePair l acc unsigned operand) seed

def widenPairValue {wide : Bool} (l : Layout wide) (acc unsigned : Bool) (d n : Fin 32)
    (r : Regs) : BitVec (dataSize wide) :=
  widenFold l acc unsigned (readV n (dataSize wide) r)
    (if acc then readV d (dataSize wide) r else 0)

noncomputable def widenPairModel {wide : Bool} (l : Layout wide) (acc unsigned : Bool) (d n : Fin
    32) :
    SailM Unit :=
  execute_aarch64_instrs_vector_arithmetic_unary_add_pairwise acc d.val (dataSize wide)
    l.pairs l.bits n.val unsigned



private abbrev Accumulator (esize w : Nat) := Int × Int × BitVec w × BitVec (2 * esize)

private theorem checkedSize (esize : Nat) :
    Sail.Int.toNatChecked ((2 : Int) * (esize : Int)) = 2 * esize := by
  have h : ((2 : Int) * (esize : Int)) = ((2 * esize : Nat) : Int) := by simp
  have nat (k : Nat) : Sail.Int.toNatChecked (k : Int) = k := by simp [Sail.Int.toNatChecked]
  exact (congrArg Sail.Int.toNatChecked h).trans (nat _)

private noncomputable def widenBody {esize w : Nat} (acc is_unsigned : Bool)
    (operand : BitVec w) (e : Int) (values : Accumulator esize w) : SailM (ForInStep (Accumulator
        esize w)) := do
  let (op1, op2, result, sum) := values
  let next ← do
    let w__1 ← (( do
      ((Sail.BitVec.castWidth ) <$> (Elem_read operand ((2 *i e) +i 0) esize)) ) : SailM
      (BitVec esize) )
    let w__2 ← (( do (asl_Int w__1 is_unsigned) ) : SailM Int )
    let op1 : Int := (w__2 : Int)
    let w__3 ← (( do
      ((Sail.BitVec.castWidth ) <$> (Elem_read operand ((2 *i e) +i 1) esize)) ) : SailM
      (BitVec esize) )
    let w__4 ← (( do (asl_Int w__3 is_unsigned) ) : SailM Int )
    let op2 : Int := (w__4 : Int)
    let sum : (BitVec (2 * esize)) :=
      (Sail.BitVec.castWidth (integer_subrange (op1 +i op2) ((2 *i esize) -i 1) 0))
    let result ← (( do
      if (acc : Bool)
      then
        (do
          let w__5 ← (( do
            ((Sail.BitVec.castWidth ) <$> (Elem_read result e
              (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
          (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
            (Sail.BitVec.castWidth (w__5 + sum))))
      else
        (do
          (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
            (Sail.BitVec.castWidth sum))) ) : SailM (BitVec w) )
    pure (op1, op2, result, sum)
  pure (.yield next)

private def widenStep {wide : Bool} (l : Layout wide) (acc unsigned : Bool)
    (operand : BitVec (dataSize wide)) (i : Nat) (values : Accumulator l.bits (dataSize wide)) :
    Accumulator l.bits (dataSize wide) :=
  (widenInput l unsigned operand i false, widenInput l unsigned operand i true,
    updatePair l acc unsigned operand values.2.2.1 i, widenLane l unsigned operand i)

private theorem widened_covers {wide : Bool} (l : Layout wide) :
    l.pairs * (2 * l.bits) = dataSize wide := by
  simpa only [Layout.lanes, Nat.mul_assoc, Nat.mul_comm 2 l.pairs] using l.covers

private theorem widened_inside {wide : Bool} (l : Layout wide) (i : Nat) (hi : i < l.pairs) :
    (i + 1) * (2 * l.bits) ≤ dataSize wide := by
  rw [← widened_covers l]
  exact Nat.mul_le_mul_right _ hi

private theorem widenBody_run {wide : Bool} (l : Layout wide) (acc unsigned : Bool)
    (operand : BitVec (dataSize wide)) (i : Nat) (hi : i < l.pairs)
    (values : Accumulator l.bits (dataSize wide)) (s : State) :
    widenBody acc unsigned operand i values s = .ok (.yield (widenStep l acc unsigned operand i
        values)) s := by
  have h0 : Elem_read operand ((2 : Int) * (i : Int) + 0) l.bits s =
      .ok (element operand (2 * i) l.bits) s := by
    have address : (2 : Int) * (i : Int) + 0 = ((2 * i : Nat) : Int) := by omega
    rw [address]
    exact element_run operand (2 * i) l.bits (l.srcBound _ (l.pairBound i hi false)) s
  have h1 : Elem_read operand ((2 : Int) * (i : Int) + 1) l.bits s =
      .ok (element operand (2 * i + 1) l.bits) s := by
    have address : (2 : Int) * (i : Int) + 1 = ((2 * i + 1 : Nat) : Int) := by omega
    rw [address]
    exact element_run operand (2 * i + 1) l.bits (l.srcBound _ (l.pairBound i hi true)) s
  have two : ((2 : Nat) : Int) = (2 : Int) := rfl
  have fit := widened_inside l i hi
  have read : ((Sail.BitVec.castWidth (m := 2 * l.bits)) <$>
      Elem_read values.2.2.1 (i : Int) (Sail.Int.toNatChecked ((2 : Int) * (l.bits : Int)))) s =
      .ok (element values.2.2.1 i (2 * l.bits)) s := by
    generalize h : Sail.Int.toNatChecked ((2 : Int) * (l.bits : Int)) = size
    have same : size = 2 * l.bits := h.symm.trans (checkedSize l.bits)
    clear h
    subst size
    simp only [Functor.map, EStateM.map, element_run _ _ _ fit, Sail.BitVec.castWidth_eq]
  have write (x : BitVec (2 * l.bits)) :
      Elem_set values.2.2.1 (i : Int) (Sail.Int.toNatChecked ((2 : Int) * (l.bits : Int)))
        (Sail.BitVec.castWidth x) s = .ok (insert values.2.2.1 i (2 * l.bits) x) s := by
    generalize h : Sail.Int.toNatChecked ((2 : Int) * (l.bits : Int)) = size
    have same : size = 2 * l.bits := h.symm.trans (checkedSize l.bits)
    clear h
    subst size
    simpa only [Sail.BitVec.castWidth_eq] using insert_run values.2.2.1 i (2 * l.bits) x fit s
  have input0 : ((Sail.BitVec.castWidth (m := l.bits)) <$>
      Elem_read operand ((2 : Int) * (i : Int) + 0) l.bits) s =
      .ok (element operand (2 * i) l.bits) s := by
    simp only [Functor.map, EStateM.map, h0, Sail.BitVec.castWidth_eq]
  have input1 : ((Sail.BitVec.castWidth (m := l.bits)) <$>
      Elem_read operand ((2 : Int) * (i : Int) + 1) l.bits) s =
      .ok (element operand (2 * i + 1) l.bits) s := by
    simp only [Functor.map, EStateM.map, h1, Sail.BitVec.castWidth_eq]
  cases acc <;>
    simp only [widenBody, widenStep, updatePair, widenLane, widenInput, lowBits,
      bind, EStateM.bind, two, input0, input1, extendedLane_run l.width_pos,
      read, write, pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte, Bool.toNat, Nat.add_zero]
  all_goals simp only [Int.natCast_mul, two]
  all_goals rfl

private noncomputable def widenLoop {esize datasize : Nat} (elements : Int) (acc is_unsigned : Bool)
    (operand result : BitVec datasize) (op1 op2 : Int) (sum : BitVec (2 * esize)) :
    SailM (Accumulator esize datasize) :=
  (( do
      let loop_e_lower : Nat := 0
      let loop_e_upper : Int := (elements -i 1)
      (do
        let mut loop_vars := (op1, op2, result, sum)
        for e in [loop_e_lower:loop_e_upper:1]i do
          let (op1, op2, result, sum) := loop_vars
          loop_vars ← do
            let w__1 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_read operand ((2 *i e) +i 0) esize)) ) : SailM
              (BitVec esize) )
            let w__2 ← (( do (asl_Int w__1 is_unsigned) ) : SailM Int )
            let op1 : Int := (w__2 : Int)
            let w__3 ← (( do
              ((Sail.BitVec.castWidth ) <$> (Elem_read operand ((2 *i e) +i 1) esize)) ) : SailM
              (BitVec esize) )
            let w__4 ← (( do (asl_Int w__3 is_unsigned) ) : SailM Int )
            let op2 : Int := (w__4 : Int)
            let sum : (BitVec (2 * esize)) :=
              (Sail.BitVec.castWidth (integer_subrange (op1 +i op2) ((2 *i esize) -i 1) 0))
            let result ← (( do
              if (acc : Bool)
              then
                (do
                  let w__5 ← (( do
                    ((Sail.BitVec.castWidth ) <$> (Elem_read result e
                      (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
                  (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
                    (Sail.BitVec.castWidth (w__5 + sum))))
              else
                (do
                  (Elem_set result e (Sail.Int.toNatChecked ((2 *i esize)))
                    (Sail.BitVec.castWidth sum))) ) : SailM (BitVec datasize) )
            (pure ((op1, op2, result, sum)))
        (pure loop_vars)) ) : SailM (Int × Int × (BitVec datasize) × (BitVec (2 * esize))) )

private theorem widenLoop_run {wide : Bool} (l : Layout wide) (acc unsigned : Bool)
    (operand seed : BitVec (dataSize wide)) (x y : Int) (sum : BitVec (2 * l.bits)) (s : State) :
    (do let (_, _, result, _) ← widenLoop l.pairs acc unsigned operand seed x y sum
        pure result : SailM (BitVec (dataSize wide))) s = .ok (widenFold l acc unsigned operand
            seed) s := by
  unfold widenLoop
  change EStateM.bind (EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds l.pairs) (x, y, seed, sum)
      (widenBody acc unsigned operand)) (fun v => pure v)) (fun v => pure v.2.2.1) s = _
  have ran := v10RangeFoldRunN l.pairs (widenBody acc unsigned operand) (widenStep l acc unsigned
      operand)
    (widenBody_run l acc unsigned operand) (x, y, seed, sum) s
  simp only [EStateM.bind, ran, pure, EStateM.pure]
  have proj := fold_project (List.range' 0 l.pairs) (fun (a : Accumulator l.bits _) => a.2.2.1)
    (fun a i => widenStep l acc unsigned operand i a) (updatePair l acc unsigned operand)
    (by intros; rfl) (x, y, seed, sum)
  rw [proj, widenFold]

private theorem widenFold_zero {wide : Bool} (l : Layout wide) (unsigned : Bool)
    (operand seed : BitVec (dataSize wide)) :
    widenFold l false unsigned operand seed = widenFold l false unsigned operand 0 := by
  have pos : 0 < 2 * l.bits := by have := l.width_pos; omega
  have aligned (r : BitVec (dataSize wide)) (i : Nat) :
      updatePair l false unsigned operand r i =
        Sail.BitVec.updateSubrange' r (i * (2 * l.bits)) (2 * l.bits) (widenLane l unsigned
            operand i) :=
    insert_aligned r i (2 * l.bits) pos (widenLane l unsigned operand i)
  have all : updatePair l false unsigned operand =
      fun r i => Sail.BitVec.updateSubrange' r (i * (2 * l.bits)) (2 * l.bits) (widenLane l
          unsigned operand i) :=
    funext fun r => funext (aligned r)
  rw [widenFold, widenFold, all]
  exact fold_seed (widenLane l unsigned operand) pos (widened_covers l) seed 0


private noncomputable def widenWrite {wide : Bool} (l : Layout wide) (acc unsigned : Bool) (d :
    Fin 32)
    (operand seed : BitVec (dataSize wide)) (x y : Int) (sum : BitVec (2 * l.bits)) : SailM Unit
        := do
  let (_, _, result, _) ← widenLoop l.pairs acc unsigned operand seed x y sum
  V_set d.val (dataSize wide) (Sail.BitVec.castWidth result)

private theorem widenWrite_run {wide : Bool} (l : Layout wide) (acc unsigned : Bool) (d : Fin 32)
    (operand seed : BitVec (dataSize wide)) (x y : Int) (sum : BitVec (2 * l.bits)) (s : State) :
    widenWrite l acc unsigned d operand seed x y sum s =
      V_set d.val (dataSize wide) (widenFold l acc unsigned operand seed) s := by
  have ran := widenLoop_run l acc unsigned operand seed x y sum s
  simp only [bind, EStateM.bind, pure, EStateM.pure] at ran
  cases he : widenLoop l.pairs acc unsigned operand seed x y sum s with
  | error e t => simp [he] at ran
  | ok v t =>
    rw [he] at ran
    have value := (EStateM.Result.ok.inj ran).1
    have state := (EStateM.Result.ok.inj ran).2
    subst t
    simp only [widenWrite, bind, EStateM.bind, he, Sail.BitVec.castWidth_eq, value]

private noncomputable def widenPhases {wide : Bool} (l : Layout wide) (acc is_unsigned : Bool)
    (dst src : Fin 32) :
    SailM Unit := do
  let datasize := dataSize wide
  let esize := l.bits
  let d := dst.val
  let n := src.val
  (CheckFPAdvSIMDEnabled64 ())
  let operand ← (( do ((Sail.BitVec.castWidth ) <$> (V_read n datasize)) ) : SailM
    (BitVec datasize) )
  let result ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel 4748)
      (Sail.Int.toNatChecked (datasize)))) ) : SailM (BitVec datasize) )
  let sum ← (( do
    ((Sail.BitVec.castWidth ) <$> (undefined_bitvector_at (← PreSail.occLabel 4749)
      (Sail.Int.toNatChecked ((2 *i esize))))) ) : SailM (BitVec (2 * esize)) )
  let op1 ← (( do (undefined_int_at (← PreSail.occLabel 4750) ()) ) : SailM Int )
  let op2 ← (( do (undefined_int_at (← PreSail.occLabel 4751) ()) ) : SailM Int )
  let result ← (( do
    if (acc : Bool)
    then
      (do
        ((Sail.BitVec.castWidth ) <$> (V_read d datasize)))
    else (pure (result)) ) : SailM (BitVec datasize) )
  widenWrite l acc is_unsigned dst operand result op1 op2 sum

theorem widenPairModel_run {wide : Bool} (l : Layout wide) (acc unsigned : Bool) (d n : Fin 32) :
    VectorResult.ResultEquation (widenPairModel l acc unsigned d n) [4748, 4749, 4750, 4751]
      d (widenPairValue l acc unsigned d n) := by
  intro s
  have phases : widenPairModel l acc unsigned d n = widenPhases l acc unsigned d n := rfl
  rw [phases]
  have read (i : Fin 32) (t : State) := readV_run i (dataSize wide) (dataSize_legal wide) t
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp only [widenPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked]
  | ok _ t =>
    cases acc <;>
      simp only [widenPhases, CheckFPAdvSIMDEnabled64, bind, EStateM.bind, checked, Functor.map,
        EStateM.map, read, occLabel_run, PreSail.undefined_bitvector_at, PreSail.undefined_int_at,
        PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        Sail.BitVec.castWidth_eq, widenWrite_run, widenPairValue, widenFold_zero,
        Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil] <;> rfl



def reduceLayout (wide : Bool) (size : BitVec 2) : Option (Layout wide) :=
  match size.toNat with
  | 0 => some (.byte wide)
  | 1 => some (.half wide)
  | 2 => match wide with | true => some (.word true) | false => none
  | _ => none

def longReduceProg (uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match reduceLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [] d (longReduceValue l uns n)

def widenPairProg (acc uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [4748, 4749, 4750, 4751] d (widenPairValue l acc uns d n)

private noncomputable def longReduceModelFor (uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match reduceLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => longReduceModel l uns d n

private noncomputable def widenPairModelFor (acc uns : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => widenPairModel l acc uns d n

private theorem longReduceModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    longReduceModelFor uns size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (longReduceProg uns size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : reduceLayout (q == 1#1) size with
  | none => simp only [longReduceModelFor, longReduceProg, h]; rfl
  | some l =>
    simp only [longReduceModelFor, longReduceProg, h]
    exact hVR.result_run (widenedWidth l) (longReduceModel_run l uns d n) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem widenPairModelFor_run {form : Form} {s : State} (ready : UserReady form s)
    (acc uns : Bool) (size : BitVec 2) (q : BitVec 1) (d n : Fin 32) :
    widenPairModelFor acc uns size q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (widenPairProg acc uns size q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases h : wideningLayout (q == 1#1) size with
  | none => simp only [widenPairModelFor, widenPairProg, h]; rfl
  | some l =>
    simp only [widenPairModelFor, widenPairProg, h]
    exact hVR.result_run (Shape.vector l).legal (widenPairModel_run l acc uns d n) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem sizes (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have upper : x.toNat < 4 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases vals with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

private theorem widths (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have upper : x.toNat < 2 := x.isLt
  have vals : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases vals with h | h
  · exact Or.inl (BitVec.eq_of_toNat_eq h)
  · exact Or.inr (BitVec.eq_of_toNat_eq h)
theorem step_saddlv {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.saddlv_advsimd_aarch64_instrs_vector_reduce_add_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.saddlv_advsimd_aarch64_instrs_vector_reduce_add_long
      = Form.value
      Form.saddlv_advsimd_aarch64_instrs_vector_reduce_add_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.saddlv_advsimd_aarch64_instrs_vector_reduce_add_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (longReduceProg false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (longReduceModelFor_run ready false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨17, by change 17 < 36; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E303800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 762 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_saddlv_advsimd_aarch64_instrs_vector_reduce_add_long
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_saddlv_advsimd_aarch64_instrs_vector_reduce_add_long,
      longReduceModelFor, reduceLayout, longReduceModel, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_uaddlv {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long
      = Form.value
      Form.uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (longReduceProg true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (longReduceModelFor_run ready true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨18, by change 18 < 36; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E303800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 763 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long,
      longReduceModelFor, reduceLayout, longReduceModel, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_sadalp {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise
      = Form.value
      Form.sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (widenPairProg true false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (widenPairModelFor_run ready true false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨9, by change 9 < 36; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E206800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 754 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = 1#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise,
      widenPairModelFor, wideningLayout, widenPairModel, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_saddlp {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise
      = Form.value
      Form.saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (widenPairProg false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (widenPairModelFor_run ready false false size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨10, by change 10 < 36; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E202800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 755 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = 0#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise,
      widenPairModelFor, wideningLayout, widenPairModel, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_uadalp {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise
      = Form.value
      Form.uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (widenPairProg true true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (widenPairModelFor_run ready true true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨11, by change 11 < 36; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E206800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 756 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = 1#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise,
      widenPairModelFor, wideningLayout, widenPairModel, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl
theorem step_uaddlp {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise
      = Form.value
      Form.uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (widenPairProg false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (widenPairModelFor_run ready false true size q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨12, by change 12 < 36; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E202800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 757 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = 0#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise
    (fld word 0 5) (fld word 5 5) (fld word 14 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
        _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases sizes size with rfl | rfl | rfl | rfl <;> rcases widths q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise,
      widenPairModelFor, wideningLayout, widenPairModel, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithReduce
