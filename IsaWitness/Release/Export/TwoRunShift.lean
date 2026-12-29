/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.Release.Export.FormsStepVectorArithShift
public import IsaWitness.Release.Export.FormsStepVectorArithReduceDisp
public import IsaWitness.Release.Export.FormsStepVectorArithWave3B

/-! Vector shifts by a constant, and widening, narrowing and adding with widening: which value each instruction writes, and that the model's program writes it.
The lanes count from the low bits. If the fields name no form that exists, the value functions give a number without meaning; the program lemmas ask for
fields that exist. The two narrowing forms use Q to choose between clearing the upper half and keeping the lower half. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunShift
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open IsaWitness.Release.Export.TwoRunSimdSteps
open VectorLogical VectorArithmetic VectorPermute IsaWitness.Forms.Impl.VectorLanes
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open TwoRunVectorLane

theorem element_bits {w b : Nat} (x : BitVec w) (i : Nat) (hb : 0 < b) :
    element x i b = x.extractLsb' (i * b) b := elem x i hb

private theorem shapeLane {w : Nat} (g : Shape w) (d : Nat → BitVec g.bits) (i : Nat)
    (lt : i < g.lanes) (le : w ≤ 128) :
    ((g.packed d).zeroExtend 128).extractLsb' (i * g.bits) g.bits = d i := by
  have ⟨hb, total⟩ := dims g
  have fit := Nat.mul_le_mul_right g.bits lt
  rw [Nat.succ_mul, total] at fit
  rw [extendLane _ _ fit le]
  exact unpack d hb i _ lt fit

private theorem packedLane {wide : Bool} (l : Layout wide) (d : Nat → BitVec l.bits) (i : Nat)
    (lt : i < l.lanes) :
    ((packed l d).zeroExtend 128).extractLsb' (i * l.bits) l.bits = d i := by
  have hb : 0 < l.bits := by cases wide <;> cases l <;> decide
  have total : l.lanes * l.bits = dataSize wide := by cases wide <;> cases l <;> decide
  have fit := Nat.mul_le_mul_right l.bits lt
  rw [Nat.succ_mul, total] at fit
  rw [extendLane _ _ fit (by cases wide <;> decide)]
  exact unpack d hb i _ lt fit

-- Source VectorArithmetic/Data8.lean:543 and Data9.lean:725. Same geometry guard as ADD.

private theorem readD (s : State) (i : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV i 64 s.regs = sliceV (bank s) i false :=
  readSlice s i false

private theorem readQ (s : State) (i : Fin 32) :
    IsaWitness.Forms.Impl.SimdReg.readV i 128 s.regs = bank s i := rfl

def part (v : Bank) (high : Bool) (i : Fin 32) : BitVec 64 :=
  if high then (v i).extractLsb' 64 64 else sliceV v i false

private theorem readPart (s : State) (high : Bool) (i : Fin 32) :
    Parts.read high i s.regs = part (bank s) high i := by
  simp only [Parts.read, part, readQ, readD, high_eq]

private theorem longLane (l : Layout false) (d : Nat → BitVec (2 * l.bits))
    (i : Nat) (lt : i < l.lanes) :
    ((List.range' 0 l.lanes).foldl (fun (r : BitVec 128) j =>
      IsaWitness.Forms.Impl.VectorLanes.insert r j (2 * l.bits) (d j)) 0).extractLsb'
      (i * (2 * l.bits)) (2 * l.bits) = d i := by
  have fit := Nat.mul_le_mul_right (2 * l.bits) lt
  rw [Nat.succ_mul, show l.lanes * (2 * l.bits) = 128 by cases l <;> decide] at fit
  exact unpack d (by cases l <;> decide) i _ lt fit

def splice (high : Bool) (old fresh : BitVec 64) : BitVec (dataSize high) :=
  match high with
  | false => fresh
  | true => fresh +++ old

private theorem writePart (s : State) (high : Bool) (i : Fin 32) (fresh : BitVec 64) :
    Parts.write high i fresh s.regs = splice high (sliceV (bank s) i false) fresh := by
  cases high <;> simp only [Parts.write, splice, readD] <;> rfl

private theorem spliceLane (high : Bool) (old fresh : BitVec 64) (k b : Nat) (fit : k + b ≤ 64) :
    ((splice high old fresh).zeroExtend 128).extractLsb' ((if high then 64 else 0) + k) b =
      fresh.extractLsb' k b := by
  cases high
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, splice]
    exact extendLane _ _ fit (by decide)
  · change (BitVec.zeroExtend 128 (fresh +++ old)).extractLsb' (64 + k) b = _
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.add_assoc,
      show ¬ 64 + (k + j) < 64 by omega, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem shortLane (high : Bool) (old : BitVec 64) (l : Layout false)
    (d : Nat → BitVec l.bits) (i : Nat) (lt : i < l.lanes) :
    ((splice high old (packed l d)).zeroExtend 128).extractLsb'
      ((if high then 64 else 0) + i * l.bits) l.bits = d i := by
  have fit := Nat.mul_le_mul_right l.bits lt
  rw [Nat.succ_mul, show l.lanes * l.bits = 64 by cases l <;> decide] at fit
  erw [spliceLane high old (packed l d) _ _ fit]
  exact unpack d (by cases l <;> decide) i _ lt fit

private theorem spliceLow (high : Bool) (old fresh : BitVec 64) (h : high = true) :
    ((splice high old fresh).zeroExtend 128).extractLsb' 0 64 = old := by
  subst high
  change (BitVec.zeroExtend 128 (fresh +++ old)).extractLsb' 0 64 = old
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  exact BitVec.extractLsb'_append_eq_right

def shlVectorResult (x : ShlVector.Fields) (r : Regs) : BitVec (dataSize (ShlVector.wide x)) :=
  match ShlVector.selected x.immh (ShlVector.wide x) with
  | none => 0
  | some l => ShiftLeft.value l (ShlVector.amount l x.immh x.immb) (ShlVector.src x) r

theorem shlVector_program (x : ShlVector.Fields) (valid : (ShlVector.selected x.immh (ShlVector.wide x)).isSome = true) :
    ShlVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4799] x.val.rd.toFin (shlVectorResult x) := by
  cases h : ShlVector.selected x.immh (ShlVector.wide x) with
  | none => simp [h] at valid
  | some l =>
    unfold shlVectorResult
    simp only [ShlVector.exec, PairSpec.exec, h]
    rfl

def shlVectorV (v : Bank) (x : ShlVector.Fields) : BitVec 128 :=
  match ShlVector.selected x.immh (ShlVector.wide x) with
  | none => 0
  | some l => (packed l (ShiftLeft.lane l (ShlVector.amount l x.immh x.immb) (sliceV v (ShlVector.src x) (ShlVector.wide x)))).zeroExtend 128

theorem shlVectorV_value (s : State) (x : ShlVector.Fields) :
    (shlVectorResult x s.regs).zeroExtend 128 = shlVectorV (bank s) x := by
  cases h : ShlVector.selected x.immh (ShlVector.wide x) <;>
    simp [shlVectorV, shlVectorResult, h, ShiftLeft.value, readSlice]

theorem shlVectorV_lane (v : Bank) (x : ShlVector.Fields) {l : Layout (ShlVector.wide x)}
    (ok : ShlVector.selected x.immh (ShlVector.wide x) = some l) (i : Nat) (lt : i < l.lanes) :
    (shlVectorV v x).extractLsb' (i * l.bits) l.bits =
      (v (ShlVector.src x)).extractLsb' (i * l.bits) l.bits <<< ShlVector.amount l x.immh x.immb := by
  simp only [shlVectorV, ok]
  rw [packedLane _ _ _ lt]
  have fit := Nat.mul_le_mul_right l.bits lt
  have dim := dims (.vector l)
  change 0 < l.bits ∧ l.lanes * l.bits = dataSize (ShlVector.wide x) at dim
  rw [Nat.succ_mul, dim.2] at fit
  unfold ShiftLeft.lane sliceV
  rw [elem _ _ dim.1, sliceLane _ _ fit]

theorem shlVectorV_high (v : Bank) (x : ShlVector.Fields) (h : ShlVector.wide x = false) :
    (shlVectorV v x).extractLsb' 64 64 = 0 := by
  unfold shlVectorV
  split
  · simp
  · exact narrow_high _ (by rw [h]; decide)

theorem ushrVector_program (x : UshrVector.Fields) (valid : (UshrVector.selected x.immh x.q).isSome = true) :
    UshrVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4980, 4981] x.val.rd.toFin (UshrVector.result x) := by
  simp only [UshrVector.exec, valid, ↓reduceIte]
  rfl

def ushrVectorV (v : Bank) (x : UshrVector.Fields) : BitVec 128 :=
  match UshrVector.selected x.immh x.q with
  | none => 0
  | some l => (UnsignedRightShift.packed l (UnsignedRightShiftForms.amount x.immh x.immb) false true (sliceV v (UshrVector.src x) (x.q == 1#1)) 0).zeroExtend 128

theorem ushrVectorV_value (s : State) (x : UshrVector.Fields) :
    (UshrVector.result x s.regs).zeroExtend 128 = ushrVectorV (bank s) x := by
  cases h : UshrVector.selected x.immh x.q <;>
    simp [ushrVectorV, UshrVector.result, h, UnsignedRightShift.value, UnsignedRightShift.valueFor, readSlice]

theorem ushrVectorV_lane (v : Bank) (x : UshrVector.Fields) {l : Shape (dataSize (x.q == 1#1))}
    (ok : UshrVector.selected x.immh x.q = some l) (i : Nat) (lt : i < l.lanes) :
    (ushrVectorV v x).extractLsb' (i * l.bits) l.bits =
      UnsignedRightShift.laneValue l (UnsignedRightShiftForms.amount x.immh x.immb) false true (sliceV v (UshrVector.src x) (x.q == 1#1)) 0 i := by
  simp only [ushrVectorV, ok]
  exact shapeLane l (UnsignedRightShift.laneValue l (UnsignedRightShiftForms.amount x.immh x.immb) false true (sliceV v (UshrVector.src x) (x.q == 1#1)) 0) i lt (by unfold dataSize; split <;> decide)

theorem ushrVectorV_high (v : Bank) (x : UshrVector.Fields) (h : (x.q == 1#1) = false) :
    (ushrVectorV v x).extractLsb' 64 64 = 0 := by
  unfold ushrVectorV
  split
  · simp
  · exact narrow_high _ (by rw [h]; decide)

theorem sshrVector_program (x : SshrVector.Fields) (valid : (SshrVector.selected x.immh x.q).isSome = true) :
    SshrVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4980, 4981] x.val.rd.toFin (SshrVector.result x) := by
  simp only [SshrVector.exec, valid, ↓reduceIte]
  rfl

def sshrVectorV (v : Bank) (x : SshrVector.Fields) : BitVec 128 :=
  match SshrVector.selected x.immh x.q with
  | none => 0
  | some l => (UnsignedRightShift.packed l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SshrVector.src x) (x.q == 1#1)) 0).zeroExtend 128

theorem sshrVectorV_value (s : State) (x : SshrVector.Fields) :
    (SshrVector.result x s.regs).zeroExtend 128 = sshrVectorV (bank s) x := by
  cases h : SshrVector.selected x.immh x.q <;>
    simp [sshrVectorV, SshrVector.result, h, UnsignedRightShift.valueFor, readSlice]

theorem sshrVectorV_lane (v : Bank) (x : SshrVector.Fields) {l : Shape (dataSize (x.q == 1#1))}
    (ok : SshrVector.selected x.immh x.q = some l) (i : Nat) (lt : i < l.lanes) :
    (sshrVectorV v x).extractLsb' (i * l.bits) l.bits =
      UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SshrVector.src x) (x.q == 1#1)) 0 i := by
  simp only [sshrVectorV, ok]
  exact shapeLane l (UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SshrVector.src x) (x.q == 1#1)) 0) i lt (by unfold dataSize; split <;> decide)

theorem sshrVectorV_high (v : Bank) (x : SshrVector.Fields) (h : (x.q == 1#1) = false) :
    (sshrVectorV v x).extractLsb' 64 64 = 0 := by
  unfold sshrVectorV
  split
  · simp
  · exact narrow_high _ (by rw [h]; decide)

def ushllResult (x : Ushll.Fields) (r : Regs) : BitVec (128) :=
  match Ushll.selected x.immh with
  | none => 0
  | some l => WidenShift.value l (Ushll.amount l x.immh x.immb) true (Ushll.high x) (Ushll.dst x) (Ushll.src x) r

theorem ushll_program (x : Ushll.Fields) (valid : (Ushll.selected x.immh).isSome = true) :
    Ushll.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4982, 4983] x.val.rd.toFin (ushllResult x) := by
  cases h : Ushll.selected x.immh with
  | none => simp [h] at valid
  | some l =>
    unfold ushllResult
    simp only [Ushll.exec, PairSpec.exec, h]
    rfl

def ushllV (v : Bank) (x : Ushll.Fields) : BitVec 128 :=
  match Ushll.selected x.immh with
  | none => 0
  | some l => (WidenShift.packedResult l (Ushll.amount l x.immh x.immb) true (part v (Ushll.high x) (Ushll.src x))).zeroExtend 128

theorem ushllV_value (s : State) (x : Ushll.Fields) :
    (ushllResult x s.regs).zeroExtend 128 = ushllV (bank s) x := by
  cases h : Ushll.selected x.immh <;>
    simp [ushllV, ushllResult, h, WidenShift.value, readPart]

theorem ushllV_lane (v : Bank) (x : Ushll.Fields) {l : Layout false}
    (ok : Ushll.selected x.immh = some l) (i : Nat) (lt : i < l.lanes) :
    (ushllV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      WidenShift.laneValue l (Ushll.amount l x.immh x.immb) true (part v (Ushll.high x) (Ushll.src x)) i := by
  simp only [ushllV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  exact longLane l (WidenShift.laneValue l (Ushll.amount l x.immh x.immb) true (part v (Ushll.high x) (Ushll.src x))) i lt

def sshllResult (x : Sshll.Fields) (r : Regs) : BitVec (128) :=
  match Sshll.selected x.immh with
  | none => 0
  | some l => WidenShift.value l (Sshll.amount l x.immh x.immb) false (Sshll.high x) (Sshll.dst x) (Sshll.src x) r

theorem sshll_program (x : Sshll.Fields) (valid : (Sshll.selected x.immh).isSome = true) :
    Sshll.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4982, 4983] x.val.rd.toFin (sshllResult x) := by
  cases h : Sshll.selected x.immh with
  | none => simp [h] at valid
  | some l =>
    unfold sshllResult
    simp only [Sshll.exec, PairSpec.exec, h]
    rfl

def sshllV (v : Bank) (x : Sshll.Fields) : BitVec 128 :=
  match Sshll.selected x.immh with
  | none => 0
  | some l => (WidenShift.packedResult l (Sshll.amount l x.immh x.immb) false (part v (Sshll.high x) (Sshll.src x))).zeroExtend 128

theorem sshllV_value (s : State) (x : Sshll.Fields) :
    (sshllResult x s.regs).zeroExtend 128 = sshllV (bank s) x := by
  cases h : Sshll.selected x.immh <;>
    simp [sshllV, sshllResult, h, WidenShift.value, readPart]

theorem sshllV_lane (v : Bank) (x : Sshll.Fields) {l : Layout false}
    (ok : Sshll.selected x.immh = some l) (i : Nat) (lt : i < l.lanes) :
    (sshllV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      WidenShift.laneValue l (Sshll.amount l x.immh x.immb) false (part v (Sshll.high x) (Sshll.src x)) i := by
  simp only [sshllV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  exact longLane l (WidenShift.laneValue l (Sshll.amount l x.immh x.immb) false (part v (Sshll.high x) (Sshll.src x))) i lt

def xtnResult (x : Xtn.Fields) (r : Regs) : BitVec (dataSize (Xtn.high x)) :=
  match Xtn.selected x.size with
  | none => 0
  | some l => Narrow.value l (Xtn.high x) (Xtn.dst x) (Xtn.src x) r

theorem xtn_program (x : Xtn.Fields) (valid : (Xtn.selected x.size).isSome = true) :
    Xtn.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [5030, 5031] x.rd.toFin (xtnResult x) := by
  cases h : Xtn.selected x.size with
  | none => simp [h] at valid
  | some l =>
    unfold xtnResult
    simp only [Xtn.exec, PairSpec.exec, h]
    rfl

def xtnV (v : Bank) (x : Xtn.Fields) : BitVec 128 :=
  match Xtn.selected x.size with
  | none => 0
  | some l => (splice (Xtn.high x) (sliceV v (Xtn.dst x) false) (Narrow.packedResult l (v (Xtn.src x)))).zeroExtend 128

theorem xtnV_value (s : State) (x : Xtn.Fields) :
    (xtnResult x s.regs).zeroExtend 128 = xtnV (bank s) x := by
  cases h : Xtn.selected x.size <;>
    simp [xtnV, xtnResult, h, Narrow.value, writePart, readQ]

theorem xtnV_lane (v : Bank) (x : Xtn.Fields) {l : Layout false}
    (ok : Xtn.selected x.size = some l) (i : Nat) (lt : i < l.lanes) :
    (xtnV v x).extractLsb' ((if Xtn.high x then 64 else 0) + i * l.bits) l.bits =
      Narrow.laneValue l (v (Xtn.src x)) i := by
  simp only [xtnV, ok]
  exact shortLane _ _ l (Narrow.laneValue l (v (Xtn.src x))) i lt

theorem xtnV_low (v : Bank) (x : Xtn.Fields) {l : Layout false}
    (ok : Xtn.selected x.size = some l) (h : Xtn.high x = true) :
    (xtnV v x).extractLsb' 0 64 = (v (Xtn.dst x)).extractLsb' 0 64 := by
  simp only [xtnV, ok]
  exact spliceLow _ _ _ h

theorem xtnV_high (v : Bank) (x : Xtn.Fields) (h : Xtn.high x = false) :
    (xtnV v x).extractLsb' 64 64 = 0 := by
  unfold xtnV
  split
  · simp
  · exact narrow_high _ (by rw [h]; decide)

def shrnResult (x : Shrn.Fields) (r : Regs) : BitVec (dataSize (Shrn.high x)) :=
  match Shrn.selected x.immh with
  | none => 0
  | some l => RightNarrow.value l (Shrn.amount x.immh x.immb) (Shrn.high x) (Shrn.dst x) (Shrn.src x) r

theorem shrn_program (x : Shrn.Fields) (valid : (Shrn.selected x.immh).isSome = true) :
    Shrn.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4740, 4741] x.val.rd.toFin (shrnResult x) := by
  cases h : Shrn.selected x.immh with
  | none => simp [h] at valid
  | some l =>
    unfold shrnResult
    simp only [Shrn.exec, PairSpec.exec, h]
    rfl

def shrnV (v : Bank) (x : Shrn.Fields) : BitVec 128 :=
  match Shrn.selected x.immh with
  | none => 0
  | some l => (splice (Shrn.high x) (sliceV v (Shrn.dst x) false) (RightNarrow.packedResult l (Shrn.amount x.immh x.immb) false (v (Shrn.src x)))).zeroExtend 128

theorem shrnV_value (s : State) (x : Shrn.Fields) :
    (shrnResult x s.regs).zeroExtend 128 = shrnV (bank s) x := by
  cases h : Shrn.selected x.immh <;>
    simp [shrnV, shrnResult, h, RightNarrow.value, RightNarrow.valueWithRounding, writePart, readQ]

theorem shrnV_lane (v : Bank) (x : Shrn.Fields) {l : Layout false}
    (ok : Shrn.selected x.immh = some l) (i : Nat) (lt : i < l.lanes) :
    (shrnV v x).extractLsb' ((if Shrn.high x then 64 else 0) + i * l.bits) l.bits =
      RightNarrow.laneValue l (Shrn.amount x.immh x.immb) false (v (Shrn.src x)) i := by
  simp only [shrnV, ok]
  exact shortLane _ _ l (RightNarrow.laneValue l (Shrn.amount x.immh x.immb) false (v (Shrn.src x))) i lt

theorem shrnV_low (v : Bank) (x : Shrn.Fields) {l : Layout false}
    (ok : Shrn.selected x.immh = some l) (h : Shrn.high x = true) :
    (shrnV v x).extractLsb' 0 64 = (v (Shrn.dst x)).extractLsb' 0 64 := by
  simp only [shrnV, ok]
  exact spliceLow _ _ _ h

theorem shrnV_high (v : Bank) (x : Shrn.Fields) (h : Shrn.high x = false) :
    (shrnV v x).extractLsb' 64 64 = 0 := by
  unfold shrnV
  split
  · simp
  · exact narrow_high _ (by rw [h]; decide)

theorem usraVector_program (x : UsraVector.Fields) (valid : (UsraVector.selected x.immh x.q).isSome = true) :
    UsraVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4980, 4981] x.val.rd.toFin (UsraVector.result x) := by
  simp only [UsraVector.exec, valid, ↓reduceIte]
  rfl

def usraVectorV (v : Bank) (x : UsraVector.Fields) : BitVec 128 :=
  match UsraVector.selected x.immh x.q with
  | none => 0
  | some l => (UnsignedRightShift.packed l (ImmediateRightShiftForms.amount x.immh x.immb) false true (sliceV v (UsraVector.src x) (x.q == 1#1)) (sliceV v (UsraVector.dst x) (x.q == 1#1))).zeroExtend 128

theorem usraVectorV_value (s : State) (x : UsraVector.Fields) :
    (UsraVector.result x s.regs).zeroExtend 128 = usraVectorV (bank s) x := by
  cases h : UsraVector.selected x.immh x.q <;>
    simp [usraVectorV, UsraVector.result, h, UnsignedRightShift.valueFor, readSlice]

theorem usraVectorV_lane (v : Bank) (x : UsraVector.Fields) {l : Shape (dataSize (x.q == 1#1))}
    (ok : UsraVector.selected x.immh x.q = some l) (i : Nat) (lt : i < l.lanes) :
    (usraVectorV v x).extractLsb' (i * l.bits) l.bits =
      UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false true (sliceV v (UsraVector.src x) (x.q == 1#1)) (sliceV v (UsraVector.dst x) (x.q == 1#1)) i := by
  simp only [usraVectorV, ok]
  exact shapeLane l (UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false true (sliceV v (UsraVector.src x) (x.q == 1#1)) (sliceV v (UsraVector.dst x) (x.q == 1#1))) i lt (by unfold dataSize; split <;> decide)

theorem usraVectorV_high (v : Bank) (x : UsraVector.Fields) (h : (x.q == 1#1) = false) :
    (usraVectorV v x).extractLsb' 64 64 = 0 := by
  unfold usraVectorV
  split
  · simp
  · exact narrow_high _ (by rw [h]; decide)

theorem ssraVector_program (x : SsraVector.Fields) (valid : (SsraVector.selected x.immh x.q).isSome = true) :
    SsraVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4980, 4981] x.val.rd.toFin (SsraVector.result x) := by
  simp only [SsraVector.exec, valid, ↓reduceIte]
  rfl

def ssraVectorV (v : Bank) (x : SsraVector.Fields) : BitVec 128 :=
  match SsraVector.selected x.immh x.q with
  | none => 0
  | some l => (UnsignedRightShift.packed l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SsraVector.src x) (x.q == 1#1)) (sliceV v (SsraVector.dst x) (x.q == 1#1))).zeroExtend 128

theorem ssraVectorV_value (s : State) (x : SsraVector.Fields) :
    (SsraVector.result x s.regs).zeroExtend 128 = ssraVectorV (bank s) x := by
  cases h : SsraVector.selected x.immh x.q <;>
    simp [ssraVectorV, SsraVector.result, h, UnsignedRightShift.valueFor, readSlice]

theorem ssraVectorV_lane (v : Bank) (x : SsraVector.Fields) {l : Shape (dataSize (x.q == 1#1))}
    (ok : SsraVector.selected x.immh x.q = some l) (i : Nat) (lt : i < l.lanes) :
    (ssraVectorV v x).extractLsb' (i * l.bits) l.bits =
      UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SsraVector.src x) (x.q == 1#1)) (sliceV v (SsraVector.dst x) (x.q == 1#1)) i := by
  simp only [ssraVectorV, ok]
  exact shapeLane l (UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SsraVector.src x) (x.q == 1#1)) (sliceV v (SsraVector.dst x) (x.q == 1#1))) i lt (by unfold dataSize; split <;> decide)

theorem ssraVectorV_high (v : Bank) (x : SsraVector.Fields) (h : (x.q == 1#1) = false) :
    (ssraVectorV v x).extractLsb' 64 64 = 0 := by
  unfold ssraVectorV
  split
  · simp
  · exact narrow_high _ (by rw [h]; decide)

def uaddlResult (x : Uaddl.Fields) (r : Regs) : BitVec (128) :=
  match Uaddl.selected x with
  | none => 0
  | some l => WidenAdd.Long.value l false true (Uaddl.high x) (Uaddl.src x) (Uaddl.right x) r

theorem uaddl_program (x : Uaddl.Fields) (valid : (Uaddl.selected x).isSome = true) :
    Uaddl.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4752, 4753, 4754, 4755] x.rd.toFin (uaddlResult x) := by
  cases h : Uaddl.selected x with
  | none => simp [h] at valid
  | some l =>
    unfold uaddlResult
    simp only [Uaddl.exec, PairSpec.exec, h]
    rfl

def uaddlV (v : Bank) (x : Uaddl.Fields) : BitVec 128 :=
  match Uaddl.selected x with
  | none => 0
  | some l => (WidenAdd.Long.packedResult l false true (part v (Uaddl.high x) (Uaddl.src x)) (part v (Uaddl.high x) (Uaddl.right x))).zeroExtend 128

theorem uaddlV_value (s : State) (x : Uaddl.Fields) :
    (uaddlResult x s.regs).zeroExtend 128 = uaddlV (bank s) x := by
  cases h : Uaddl.selected x <;>
    simp [uaddlV, uaddlResult, h, WidenAdd.Long.value, readPart]

theorem uaddlV_lane (v : Bank) (x : Uaddl.Fields) {l : Layout false}
    (ok : Uaddl.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (uaddlV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      WidenAdd.Long.laneValue l false true (part v (Uaddl.high x) (Uaddl.src x)) (part v (Uaddl.high x) (Uaddl.right x)) i := by
  simp only [uaddlV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  exact longLane l (WidenAdd.Long.laneValue l false true (part v (Uaddl.high x) (Uaddl.src x)) (part v (Uaddl.high x) (Uaddl.right x))) i lt

def uaddwResult (x : Uaddw.Fields) (r : Regs) : BitVec (128) :=
  match Uaddw.selected x with
  | none => 0
  | some l => WidenAdd.Wide.value l false true (Uaddw.high x) (Uaddw.src x) (Uaddw.right x) r

theorem uaddw_program (x : Uaddw.Fields) (valid : (Uaddw.selected x).isSome = true) :
    Uaddw.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4756, 4757, 4758, 4759] x.rd.toFin (uaddwResult x) := by
  cases h : Uaddw.selected x with
  | none => simp [h] at valid
  | some l =>
    unfold uaddwResult
    simp only [Uaddw.exec, PairSpec.exec, h]
    rfl

def uaddwV (v : Bank) (x : Uaddw.Fields) : BitVec 128 :=
  match Uaddw.selected x with
  | none => 0
  | some l => (WidenAdd.Wide.packedResult l false true (v (Uaddw.src x)) (part v (Uaddw.high x) (Uaddw.right x))).zeroExtend 128

theorem uaddwV_value (s : State) (x : Uaddw.Fields) :
    (uaddwResult x s.regs).zeroExtend 128 = uaddwV (bank s) x := by
  cases h : Uaddw.selected x <;>
    simp [uaddwV, uaddwResult, h, WidenAdd.Wide.value, readPart, readQ]

theorem uaddwV_lane (v : Bank) (x : Uaddw.Fields) {l : Layout false}
    (ok : Uaddw.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (uaddwV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      WidenAdd.Wide.laneValue l false true (v (Uaddw.src x)) (part v (Uaddw.high x) (Uaddw.right x)) i := by
  simp only [uaddwV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  exact longLane l (WidenAdd.Wide.laneValue l false true (v (Uaddw.src x)) (part v (Uaddw.high x) (Uaddw.right x))) i lt

def saddlResult (x : Saddl.Fields) (r : Regs) : BitVec (128) :=
  match Saddl.selected x with
  | none => 0
  | some l => WidenAdd.Long.value l false false (Saddl.high x) (Saddl.src x) (Saddl.right x) r

theorem saddl_program (x : Saddl.Fields) (valid : (Saddl.selected x).isSome = true) :
    Saddl.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4752, 4753, 4754, 4755] x.rd.toFin (saddlResult x) := by
  cases h : Saddl.selected x with
  | none => simp [h] at valid
  | some l =>
    unfold saddlResult
    simp only [Saddl.exec, PairSpec.exec, h]
    rfl

def saddlV (v : Bank) (x : Saddl.Fields) : BitVec 128 :=
  match Saddl.selected x with
  | none => 0
  | some l => (WidenAdd.Long.packedResult l false false (part v (Saddl.high x) (Saddl.src x)) (part v (Saddl.high x) (Saddl.right x))).zeroExtend 128

theorem saddlV_value (s : State) (x : Saddl.Fields) :
    (saddlResult x s.regs).zeroExtend 128 = saddlV (bank s) x := by
  cases h : Saddl.selected x <;>
    simp [saddlV, saddlResult, h, WidenAdd.Long.value, readPart]

theorem saddlV_lane (v : Bank) (x : Saddl.Fields) {l : Layout false}
    (ok : Saddl.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (saddlV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      WidenAdd.Long.laneValue l false false (part v (Saddl.high x) (Saddl.src x)) (part v (Saddl.high x) (Saddl.right x)) i := by
  simp only [saddlV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  exact longLane l (WidenAdd.Long.laneValue l false false (part v (Saddl.high x) (Saddl.src x)) (part v (Saddl.high x) (Saddl.right x))) i lt

def saddwResult (x : Saddw.Fields) (r : Regs) : BitVec (128) :=
  match Saddw.selected x with
  | none => 0
  | some l => WidenAdd.Wide.value l false false (Saddw.high x) (Saddw.src x) (Saddw.right x) r

theorem saddw_program (x : Saddw.Fields) (valid : (Saddw.selected x).isSome = true) :
    Saddw.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4756, 4757, 4758, 4759] x.rd.toFin (saddwResult x) := by
  cases h : Saddw.selected x with
  | none => simp [h] at valid
  | some l =>
    unfold saddwResult
    simp only [Saddw.exec, PairSpec.exec, h]
    rfl

def saddwV (v : Bank) (x : Saddw.Fields) : BitVec 128 :=
  match Saddw.selected x with
  | none => 0
  | some l => (WidenAdd.Wide.packedResult l false false (v (Saddw.src x)) (part v (Saddw.high x) (Saddw.right x))).zeroExtend 128

theorem saddwV_value (s : State) (x : Saddw.Fields) :
    (saddwResult x s.regs).zeroExtend 128 = saddwV (bank s) x := by
  cases h : Saddw.selected x <;>
    simp [saddwV, saddwResult, h, WidenAdd.Wide.value, readPart, readQ]

theorem saddwV_lane (v : Bank) (x : Saddw.Fields) {l : Layout false}
    (ok : Saddw.selected x = some l) (i : Nat) (lt : i < l.lanes) :
    (saddwV v x).extractLsb' (i * (2 * l.bits)) (2 * l.bits) =
      WidenAdd.Wide.laneValue l false false (v (Saddw.src x)) (part v (Saddw.high x) (Saddw.right x)) i := by
  simp only [saddwV, ok, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  exact longLane l (WidenAdd.Wide.laneValue l false false (v (Saddw.src x)) (part v (Saddw.high x) (Saddw.right x))) i lt

theorem shlScalar_program (x : ShlScalar.Fields) (valid : (ShlScalar.selected x.immh).isSome = true) :
    ShlScalar.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4799] x.rd.toFin (ShlScalar.result x) := by
  simp only [ShlScalar.exec, valid, ↓reduceIte]
  rfl

def shlScalarV (v : Bank) (x : ShlScalar.Fields) : BitVec 128 :=
  match ShlScalar.selected x.immh with
  | none => 0
  | some l => (l.packed (ShiftLeftScalar.lane l (leftAmount x.immh x.immb) (sliceV v (ShlScalar.src x) false))).zeroExtend 128

theorem shlScalarV_value (s : State) (x : ShlScalar.Fields) :
    (ShlScalar.result x s.regs).zeroExtend 128 = shlScalarV (bank s) x := by
  cases h : ShlScalar.selected x.immh <;>
    simp [shlScalarV, ShlScalar.result, h, ShiftLeftScalar.value, readD]

theorem shlScalarV_lane (v : Bank) (x : ShlScalar.Fields) {l : Shape (64)}
    (ok : ShlScalar.selected x.immh = some l) (i : Nat) (lt : i < l.lanes) :
    (shlScalarV v x).extractLsb' (i * l.bits) l.bits =
      ShiftLeftScalar.lane l (leftAmount x.immh x.immb) (sliceV v (ShlScalar.src x) false) i := by
  simp only [shlScalarV, ok]
  exact shapeLane l (ShiftLeftScalar.lane l (leftAmount x.immh x.immb) (sliceV v (ShlScalar.src x) false)) i lt (by decide)

theorem shlScalarV_high (v : Bank) (x : ShlScalar.Fields) :
    (shlScalarV v x).extractLsb' 64 64 = 0 := by
  unfold shlScalarV
  split
  · simp
  · exact narrow_high _ (by decide)

theorem ushrScalar_program (x : UshrScalar.Fields) (valid : (UshrScalar.selected x.immh).isSome = true) :
    UshrScalar.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4980, 4981] x.rd.toFin (UshrScalar.result x) := by
  simp only [UshrScalar.exec, valid, ↓reduceIte]
  rfl

def ushrScalarV (v : Bank) (x : UshrScalar.Fields) : BitVec 128 :=
  match UshrScalar.selected x.immh with
  | none => 0
  | some l => (UnsignedRightShift.packed l (UnsignedRightShiftForms.amount x.immh x.immb) false true (sliceV v (UshrScalar.src x) false) 0).zeroExtend 128

theorem ushrScalarV_value (s : State) (x : UshrScalar.Fields) :
    (UshrScalar.result x s.regs).zeroExtend 128 = ushrScalarV (bank s) x := by
  cases h : UshrScalar.selected x.immh <;>
    simp [ushrScalarV, UshrScalar.result, h, UnsignedRightShift.value, UnsignedRightShift.valueFor, readD]

theorem ushrScalarV_lane (v : Bank) (x : UshrScalar.Fields) {l : Shape (64)}
    (ok : UshrScalar.selected x.immh = some l) (i : Nat) (lt : i < l.lanes) :
    (ushrScalarV v x).extractLsb' (i * l.bits) l.bits =
      UnsignedRightShift.laneValue l (UnsignedRightShiftForms.amount x.immh x.immb) false true (sliceV v (UshrScalar.src x) false) 0 i := by
  simp only [ushrScalarV, ok]
  exact shapeLane l (UnsignedRightShift.laneValue l (UnsignedRightShiftForms.amount x.immh x.immb) false true (sliceV v (UshrScalar.src x) false) 0) i lt (by decide)

theorem ushrScalarV_high (v : Bank) (x : UshrScalar.Fields) :
    (ushrScalarV v x).extractLsb' 64 64 = 0 := by
  unfold ushrScalarV
  split
  · simp
  · exact narrow_high _ (by decide)

theorem sshrScalar_program (x : SshrScalar.Fields) (valid : (SshrScalar.selected x.immh).isSome = true) :
    SshrScalar.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4980, 4981] x.rd.toFin (SshrScalar.result x) := by
  simp only [SshrScalar.exec, valid, ↓reduceIte]
  rfl

def sshrScalarV (v : Bank) (x : SshrScalar.Fields) : BitVec 128 :=
  match SshrScalar.selected x.immh with
  | none => 0
  | some l => (UnsignedRightShift.packed l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SshrScalar.src x) false) 0).zeroExtend 128

theorem sshrScalarV_value (s : State) (x : SshrScalar.Fields) :
    (SshrScalar.result x s.regs).zeroExtend 128 = sshrScalarV (bank s) x := by
  cases h : SshrScalar.selected x.immh <;>
    simp [sshrScalarV, SshrScalar.result, h, UnsignedRightShift.valueFor, readD]

theorem sshrScalarV_lane (v : Bank) (x : SshrScalar.Fields) {l : Shape (64)}
    (ok : SshrScalar.selected x.immh = some l) (i : Nat) (lt : i < l.lanes) :
    (sshrScalarV v x).extractLsb' (i * l.bits) l.bits =
      UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SshrScalar.src x) false) 0 i := by
  simp only [sshrScalarV, ok]
  exact shapeLane l (UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SshrScalar.src x) false) 0) i lt (by decide)

theorem sshrScalarV_high (v : Bank) (x : SshrScalar.Fields) :
    (sshrScalarV v x).extractLsb' 64 64 = 0 := by
  unfold sshrScalarV
  split
  · simp
  · exact narrow_high _ (by decide)

theorem usraScalar_program (x : UsraScalar.Fields) (valid : (UsraScalar.selected x.immh).isSome = true) :
    UsraScalar.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4980, 4981] x.rd.toFin (UsraScalar.result x) := by
  simp only [UsraScalar.exec, valid, ↓reduceIte]
  rfl

def usraScalarV (v : Bank) (x : UsraScalar.Fields) : BitVec 128 :=
  match UsraScalar.selected x.immh with
  | none => 0
  | some l => (UnsignedRightShift.packed l (ImmediateRightShiftForms.amount x.immh x.immb) false true (sliceV v (UsraScalar.src x) false) (sliceV v (UsraScalar.dst x) false)).zeroExtend 128

theorem usraScalarV_value (s : State) (x : UsraScalar.Fields) :
    (UsraScalar.result x s.regs).zeroExtend 128 = usraScalarV (bank s) x := by
  cases h : UsraScalar.selected x.immh <;>
    simp [usraScalarV, UsraScalar.result, h, UnsignedRightShift.valueFor, readD]

theorem usraScalarV_lane (v : Bank) (x : UsraScalar.Fields) {l : Shape (64)}
    (ok : UsraScalar.selected x.immh = some l) (i : Nat) (lt : i < l.lanes) :
    (usraScalarV v x).extractLsb' (i * l.bits) l.bits =
      UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false true (sliceV v (UsraScalar.src x) false) (sliceV v (UsraScalar.dst x) false) i := by
  simp only [usraScalarV, ok]
  exact shapeLane l (UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false true (sliceV v (UsraScalar.src x) false) (sliceV v (UsraScalar.dst x) false)) i lt (by decide)

theorem usraScalarV_high (v : Bank) (x : UsraScalar.Fields) :
    (usraScalarV v x).extractLsb' 64 64 = 0 := by
  unfold usraScalarV
  split
  · simp
  · exact narrow_high _ (by decide)

theorem ssraScalar_program (x : SsraScalar.Fields) (valid : (SsraScalar.selected x.immh).isSome = true) :
    SsraScalar.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4980, 4981] x.rd.toFin (SsraScalar.result x) := by
  simp only [SsraScalar.exec, valid, ↓reduceIte]
  rfl

def ssraScalarV (v : Bank) (x : SsraScalar.Fields) : BitVec 128 :=
  match SsraScalar.selected x.immh with
  | none => 0
  | some l => (UnsignedRightShift.packed l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SsraScalar.src x) false) (sliceV v (SsraScalar.dst x) false)).zeroExtend 128

theorem ssraScalarV_value (s : State) (x : SsraScalar.Fields) :
    (SsraScalar.result x s.regs).zeroExtend 128 = ssraScalarV (bank s) x := by
  cases h : SsraScalar.selected x.immh <;>
    simp [ssraScalarV, SsraScalar.result, h, UnsignedRightShift.valueFor, readD]

theorem ssraScalarV_lane (v : Bank) (x : SsraScalar.Fields) {l : Shape (64)}
    (ok : SsraScalar.selected x.immh = some l) (i : Nat) (lt : i < l.lanes) :
    (ssraScalarV v x).extractLsb' (i * l.bits) l.bits =
      UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SsraScalar.src x) false) (sliceV v (SsraScalar.dst x) false) i := by
  simp only [ssraScalarV, ok]
  exact shapeLane l (UnsignedRightShift.laneValue l (ImmediateRightShiftForms.amount x.immh x.immb) false false (sliceV v (SsraScalar.src x) false) (sliceV v (SsraScalar.dst x) false)) i lt (by decide)

theorem ssraScalarV_high (v : Bank) (x : SsraScalar.Fields) :
    (ssraScalarV v x).extractLsb' 64 64 = 0 := by
  unfold ssraScalarV
  split
  · simp
  · exact narrow_high _ (by decide)

end IsaWitness.Release.Export.TwoRunShift
end
