/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! Vector SUB, NEG, ADDP and ADDV for whole numbers: which value each instruction writes, and that the model's program writes it. If the fields name no
form that exists, the value functions give a number without meaning; the program lemmas ask for fields that exist. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open TwoRunVectorLane

open VectorArithmetic VectorLogical VectorPermute
open IsaWitness.Forms.Impl.VectorLanes
theorem narrow_high {w : Nat} (v : BitVec w) (h : w ≤ 64) :
    (v.zeroExtend 128).extractLsb' 64 64 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have off := BitVec.getLsbD_of_ge v (64 + j) (by omega)
  simp only [BitVec.getLsbD_extractLsb', BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, off]
  simp

def subV (v : Bank) (x : SubVector.Fields) : BitVec 128 :=
  let wide := SubVector.wide x
  match SubVector.geometry x with
  | none => 0
  | some g =>
    (g.packed (binaryLane g true (sliceV v (SubVector.src x) wide) (sliceV v (SubVector.srcM x) wide))).zeroExtend 128

theorem sub_program (x : SubVector.Fields) (h : (SubVector.geometry x).isSome = true) :
    SubVector.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [3915,3916,3917] x.rd.toFin (SubVector.result x) := by
  simp only [SubVector.exec, h, ↓reduceIte]
  rfl

theorem subV_value (s : State) (x : SubVector.Fields) :
    (SubVector.result x s.regs).zeroExtend 128 = subV (bank s) x := by
  cases h : SubVector.geometry x <;>
    simp [subV, SubVector.result, h, binaryValue, width, readSlice]

theorem subV_lane (v : Bank) (f : SubVector.Fields) {g : Shape (width false (SubVector.wide f))}
    (ok : SubVector.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (subV v f).extractLsb' (i * g.bits) g.bits =
      (v f.rn.toFin).extractLsb' (i * g.bits) g.bits - (v f.rm.toFin).extractLsb' (i * g.bits) g.bits := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width false (SubVector.wide f) ≤ 128 := by
    cases SubVector.wide f <;> decide
  simp only [subV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (SubVector.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  exact congr (congrArg (fun a : BitVec g.bits => (a - ·)) (one f.rn.toFin)) (one f.rm.toFin)

theorem subV_high (v : Bank) (x : SubVector.Fields) (h : SubVector.wide x = false) :
    (subV v x).extractLsb' 64 64 = 0 := by
  have le : width false (SubVector.wide x) ≤ 64 := by rw [h]; decide
  unfold subV
  cases SubVector.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

def negV (v : Bank) (x : NegVector.Fields) : BitVec 128 :=
  let wide := NegVector.wide x
  match NegVector.geometry x with
  | none => 0
  | some g =>
    (g.packed (unaryLane g true (sliceV v (NegVector.src x) wide))).zeroExtend 128

theorem neg_program (x : NegVector.Fields) (h : (NegVector.geometry x).isSome = true) :
    NegVector.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [3911,3912] x.rd.toFin (NegVector.result x) := by
  simp only [NegVector.exec, h, ↓reduceIte]
  rfl

theorem negV_value (s : State) (x : NegVector.Fields) :
    (NegVector.result x s.regs).zeroExtend 128 = negV (bank s) x := by
  cases h : NegVector.geometry x <;>
    simp [negV, NegVector.result, h, unaryValue, width, readSlice]

theorem negV_lane (v : Bank) (f : NegVector.Fields) {g : Shape (width false (NegVector.wide f))}
    (ok : NegVector.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (negV v f).extractLsb' (i * g.bits) g.bits =
      lowBits g.bits (-((v f.rn.toFin).extractLsb' (i * g.bits) g.bits).toInt) := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width false (NegVector.wide f) ≤ 128 := by
    cases NegVector.wide f <;> decide
  simp only [negV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (NegVector.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  simp only [unaryLane, unaryInt, ↓reduceIte]
  exact congrArg (fun a : BitVec g.bits => lowBits g.bits (-a.toInt)) (one f.rn.toFin)

theorem negV_high (v : Bank) (x : NegVector.Fields) (h : NegVector.wide x = false) :
    (negV v x).extractLsb' 64 64 = 0 := by
  have le : width false (NegVector.wide x) ≤ 64 := by rw [h]; decide
  unfold negV
  cases NegVector.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

private theorem packedLane {wide : Bool} (l : Layout wide) (d : Nat → BitVec l.bits) (i : Nat)
    (lt : i < l.lanes) :
    ((packed l d).zeroExtend 128).extractLsb' (i * l.bits) l.bits = d i := by
  have hb : 0 < l.bits := by cases wide <;> cases l <;> decide
  have total : l.lanes * l.bits = dataSize wide := by cases wide <;> cases l <;> decide
  have fit := Nat.mul_le_mul_right l.bits lt
  rw [Nat.succ_mul, total] at fit
  rw [extendLane _ _ fit (by cases wide <;> decide)]
  exact unpack d hb i _ lt fit

def addpV (v : Bank) (x : AddpVector.Fields) : BitVec 128 :=
  match AddpVector.geometry x with
  | none => 0
  | some l =>
    let a := sliceV v (AddpVector.src x) (AddpVector.wide x)
    let b := sliceV v (AddpVector.srcM x) (AddpVector.wide x)
    (packed l (VectorArithmetic.pairLane l (VectorArithmetic.concat a b))).zeroExtend 128

theorem addp_program (x : AddpVector.Fields) {l : Layout (AddpVector.wide x)}
    (ok : AddpVector.geometry x = some l) :
    AddpVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [3937,3938,3939] x.rd.toFin
      (pairValue l x.rn.toFin x.rm.toFin) := by
  simp only [AddpVector.exec, PairSpec.exec, ok]
  rfl

theorem addpV_value (s : State) (x : AddpVector.Fields) {l : Layout (AddpVector.wide x)}
    (ok : AddpVector.geometry x = some l) :
    (pairValue l (AddpVector.src x) (AddpVector.srcM x) s.regs).zeroExtend 128 =
      addpV (bank s) x := by
  simp only [addpV, ok, pairValue, readSlice]

theorem addpV_lane (v : Bank) (x : AddpVector.Fields) {l : Layout (AddpVector.wide x)}
    (ok : AddpVector.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    let both := VectorArithmetic.concat (sliceV v (AddpVector.src x) (AddpVector.wide x))
      (sliceV v (AddpVector.srcM x) (AddpVector.wide x))
    (addpV v x).extractLsb' (i * l.bits) l.bits =
      both.extractLsb' (2 * i * l.bits) l.bits + both.extractLsb' ((2 * i+1) * l.bits) l.bits := by
  have pos : 0 < l.bits := (dims (.vector l)).1
  simp only [addpV, ok, packedLane l _ i lt, VectorArithmetic.pairLane, elem _ _ pos]

theorem addpV_high (v : Bank) (x : AddpVector.Fields) (h : AddpVector.wide x = false) :
    (addpV v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (AddpVector.wide x) ≤ 64 := by rw [h]; decide
  unfold addpV
  cases AddpVector.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def addvV (v : Bank) (x : Addv.Fields) : BitVec 128 :=
  match Addv.geometry x with
  | none => 0
  | some l => (tree l (sliceV v (Addv.src x) (x.q == 1#1))).zeroExtend 128

theorem addv_program (x : Addv.Fields) {l : Layout (x.q == 1#1)} (ok : Addv.geometry x = some l) :
    Addv.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (reduceSites l) x.rd.toFin
      (reduceValue l x.rn.toFin) := by
  simp only [Addv.exec, PairSpec.exec, ok]
  rfl

theorem addvV_value (s : State) (x : Addv.Fields) {l : Layout (x.q == 1#1)}
    (ok : Addv.geometry x = some l) :
    (reduceValue l (Addv.src x) s.regs).zeroExtend 128 = addvV (bank s) x := by
  simp only [addvV, ok, reduceValue, readSlice]

private theorem layoutBound {wide : Bool} (l : Layout wide) : l.bits ≤ 64 := by
  cases wide <;> cases l <;> decide

theorem addvV_lane (v : Bank) (x : Addv.Fields) {l : Layout (x.q == 1#1)}
    (ok : Addv.geometry x = some l) :
    (addvV v x).extractLsb' 0 l.bits = tree l (sliceV v x.rn.toFin (x.q == 1#1)) := by
  have le := layoutBound l
  simp only [addvV, ok]
  rw [extendLane _ _ (by omega) (by omega)]
  simp [Addv.src]

theorem addvV_high (v : Bank) (x : Addv.Fields) : (addvV v x).extractLsb' 64 64 = 0 := by
  unfold addvV
  cases Addv.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ (layoutBound l)

private theorem scalarRead (s : State) (i : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV i (width true false) s.regs = sliceV (bank s) i false :=
  readSlice s i false

def subDV (v : Bank) (x : SubScalar.Fields) : BitVec 128 :=
  let wide := SubScalar.wide x
  match SubScalar.geometry x with
  | none => 0
  | some g =>
    (g.packed (binaryLane g true (sliceV v (SubScalar.src x) wide) (sliceV v (SubScalar.srcM x) wide))).zeroExtend 128

theorem subD_program (x : SubScalar.Fields) (h : (SubScalar.geometry x).isSome = true) :
    SubScalar.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [3915,3916,3917] x.rd.toFin (SubScalar.result x) := by
  simp only [SubScalar.exec, h, ↓reduceIte]
  rfl

theorem subDV_value (s : State) (x : SubScalar.Fields) :
    (SubScalar.result x s.regs).zeroExtend 128 = subDV (bank s) x := by
  cases h : SubScalar.geometry x <;>
    simp [subDV, SubScalar.result, h, binaryValue, SubScalar.wide, scalarRead]

theorem subDV_lane (v : Bank) (f : SubScalar.Fields) {g : Shape (width true (SubScalar.wide f))}
    (ok : SubScalar.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (subDV v f).extractLsb' (i * g.bits) g.bits =
      (v f.rn.toFin).extractLsb' (i * g.bits) g.bits - (v f.rm.toFin).extractLsb' (i * g.bits) g.bits := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width true (SubScalar.wide f) ≤ 128 := by
    cases SubScalar.wide f <;> decide
  simp only [subDV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (SubScalar.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  exact congr (congrArg (fun a : BitVec g.bits => (a - ·)) (one f.rn.toFin)) (one f.rm.toFin)

theorem subDV_high (v : Bank) (x : SubScalar.Fields) :
    (subDV v x).extractLsb' 64 64 = 0 := by
  have le : width true (SubScalar.wide x) ≤ 64 := Nat.le_refl 64
  unfold subDV
  cases SubScalar.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

def negDV (v : Bank) (x : NegScalar.Fields) : BitVec 128 :=
  let wide := NegScalar.wide x
  match NegScalar.geometry x with
  | none => 0
  | some g =>
    (g.packed (unaryLane g true (sliceV v (NegScalar.src x) wide))).zeroExtend 128

theorem negD_program (x : NegScalar.Fields) (h : (NegScalar.geometry x).isSome = true) :
    NegScalar.exec.prog x =
      IsaWitness.Forms.Impl.VectorResult.prog [3911,3912] x.rd.toFin (NegScalar.result x) := by
  simp only [NegScalar.exec, h, ↓reduceIte]
  rfl

theorem negDV_value (s : State) (x : NegScalar.Fields) :
    (NegScalar.result x s.regs).zeroExtend 128 = negDV (bank s) x := by
  cases h : NegScalar.geometry x <;>
    simp [negDV, NegScalar.result, h, unaryValue, NegScalar.wide, scalarRead]

theorem negDV_lane (v : Bank) (f : NegScalar.Fields) {g : Shape (width true (NegScalar.wide f))}
    (ok : NegScalar.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (negDV v f).extractLsb' (i * g.bits) g.bits =
      lowBits g.bits (-((v f.rn.toFin).extractLsb' (i * g.bits) g.bits).toInt) := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  have le : width true (NegScalar.wide f) ≤ 128 := by
    cases NegScalar.wide f <;> decide
  simp only [negDV, ok, Shape.packed]
  rw [extendLane _ _ fit le, unpack _ hb i _ lt fit]
  have one (r : Fin 32) :
      element (sliceV v r (NegScalar.wide f)) i g.bits = (v r).extractLsb' (i * g.bits) g.bits :=
    (elem _ _ hb).trans (sliceLane (v r) _ fit)
  simp only [unaryLane, unaryInt, ↓reduceIte]
  exact congrArg (fun a : BitVec g.bits => lowBits g.bits (-a.toInt)) (one f.rn.toFin)

theorem negDV_high (v : Bank) (x : NegScalar.Fields) :
    (negDV v x).extractLsb' 64 64 = 0 := by
  have le : width true (NegScalar.wide x) ≤ 64 := Nat.le_refl 64
  unfold negDV
  cases NegScalar.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

def addpDV (v : Bank) (x : AddpScalar.Fields) : BitVec 128 :=
  match AddpScalar.geometry x with
  | none => 0
  | some l => (tree l (sliceV v (AddpScalar.src x) true)).zeroExtend 128

theorem addpD_program (x : AddpScalar.Fields) {l : Layout true} (ok : AddpScalar.geometry x = some l) :
    AddpScalar.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (reduceSites l) x.rd.toFin
      (reduceValue l x.rn.toFin) := by
  simp only [AddpScalar.exec, PairSpec.exec, ok]
  rfl

theorem addpDV_value (s : State) (x : AddpScalar.Fields) {l : Layout true}
    (ok : AddpScalar.geometry x = some l) :
    (reduceValue l (AddpScalar.src x) s.regs).zeroExtend 128 = addpDV (bank s) x := by
  simp only [addpDV, ok, reduceValue, readSlice]

theorem addpDV_lane (v : Bank) (x : AddpScalar.Fields) {l : Layout true}
    (ok : AddpScalar.geometry x = some l) :
    (addpDV v x).extractLsb' 0 l.bits = tree l (sliceV v x.rn.toFin true) := by
  have le := layoutBound l
  simp only [addpDV, ok]
  rw [extendLane _ _ (by omega) (by omega)]
  simp [AddpScalar.src]

theorem addpDV_high (v : Bank) (x : AddpScalar.Fields) : (addpDV v x).extractLsb' 64 64 = 0 := by
  unfold addpDV
  cases AddpScalar.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ (layoutBound l)

/-- Negation wraps in the width of the lane, including the most negative value. -/
private theorem lowNeg {w : Nat} (g : Shape w) (x : BitVec g.bits) :
    lowBits g.bits (-x.toInt) = -x := by
  have sizes : g.bits = 8 ∨ g.bits = 16 ∨ g.bits = 32 ∨ g.bits = 64 := by
    cases g with
    | scalar => decide
    | @vector wide l => cases wide <;> cases l <;> decide
  generalize g.bits = b at *
  rcases sizes with rfl | rfl | rfl | rfl
  · change (BitVec.ofInt 9 (-x.toInt)).extractLsb' 0 8 = _
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', BitVec.toInt]
    split <;> omega
  · change (BitVec.ofInt 17 (-x.toInt)).extractLsb' 0 16 = _
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', BitVec.toInt]
    split <;> omega
  · change (BitVec.ofInt 33 (-x.toInt)).extractLsb' 0 32 = _
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', BitVec.toInt]
    split <;> omega
  · change (BitVec.ofInt 65 (-x.toInt)).extractLsb' 0 64 = _
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', BitVec.toInt]
    split <;> omega

theorem negV_mod (v : Bank) (f : NegVector.Fields) {g : Shape (width false (NegVector.wide f))}
    (ok : NegVector.geometry f = some g) (i : Nat) (lt : i < g.lanes) :
    (negV v f).extractLsb' (i * g.bits) g.bits =
      -((v f.rn.toFin).extractLsb' (i * g.bits) g.bits) :=
  (negV_lane v f ok i lt).trans (lowNeg g _)

theorem negDV_mod (v : Bank) (f : NegScalar.Fields) (ok : NegScalar.geometry f = some .scalar) :
    (negDV v f).extractLsb' 0 64 = -((v f.rn.toFin).extractLsb' 0 64) :=
  (negDV_lane v f ok 0 (by show 0 < 1; decide)).trans (lowNeg .scalar _)

theorem addpDV_sum (v : Bank) (x : AddpScalar.Fields) (ok : AddpScalar.geometry x = some .doubleword) :
    (addpDV v x).extractLsb' 0 64 =
      (v x.rn.toFin).extractLsb' 0 64 + (v x.rn.toFin).extractLsb' 64 64 := by
  have h := addpDV_lane v x ok
  have cut : sliceV v x.rn.toFin true = v x.rn.toFin := by
    show (v x.rn.toFin).extractLsb' 0 128 = _
    simp
  rw [cut] at h
  exact h

/-- Sum the first n lanes in increasing order, with wraparound at every addition. -/
def sumLow (x : BitVec 128) (b : Nat) : Nat → BitVec b
  | 0 => 0
  | n+1 => sumLow x b n + x.extractLsb' (n * b) b

private theorem subSlice {w : Nat} (x : BitVec w) (a b i n : Nat) (fit : i + n ≤ b) :
    (x.extractLsb' a b).extractLsb' i n = x.extractLsb' (a + i) n := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [hk, show i + k < b by omega, Nat.add_assoc]

private theorem zeroPlus {n : Nat} (x : BitVec n) : (0 : BitVec n) + x = x := BitVec.zero_add x

private theorem slice64Lane (v : Bank) (r : Fin 32) (i n : Nat) (fit : i + n ≤ 64) :
    (show BitVec 64 from sliceV v r false).extractLsb' i n = (v r).extractLsb' i n :=
  sliceLane (v r) i fit

private theorem slice128Lane (v : Bank) (r : Fin 32) (i n : Nat) (fit : i + n ≤ 128) :
    (show BitVec 128 from sliceV v r true).extractLsb' i n = (v r).extractLsb' i n :=
  sliceLane (v r) i fit

private theorem tree_sum {wide : Bool} (l : Layout wide) (v : Bank) (r : Fin 32) :
    tree l (sliceV v r wide) = sumLow (v r) l.bits l.lanes := by
  cases wide <;> cases l <;>
    simp (disch := decide) only [tree, dataSize, Layout.bits, Layout.lanes, Layout.pairs, Bool.false_eq_true, ↓reduceIte,
      add8x128, add8x64, add8x32, add8x16, add8x8,
      add16x128, add16x64, add16x32, add16x16, add32x128, add32x64, add32x32,
      add64x128, add64x64, subSlice, sumLow, zeroPlus, BitVec.add_assoc,
      slice64Lane, slice128Lane, Nat.reduceAdd, Nat.reduceMul]

theorem addvV_sum (v : Bank) (x : Addv.Fields) {l : Layout (x.q == 1#1)}
    (ok : Addv.geometry x = some l) :
    (addvV v x).extractLsb' 0 l.bits = sumLow (v x.rn.toFin) l.bits l.lanes :=
  (addvV_lane v x ok).trans (tree_sum l v x.rn.toFin)

end IsaWitness.Release.Export.TwoRunSimdSteps
end
