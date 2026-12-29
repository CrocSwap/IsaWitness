/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! DUP, INS, UMOV and SMOV, which move single elements: which value each instruction writes, and that the model's program writes it. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open TwoRunVectorLane

open VectorLogical VectorTransfer IsaWitness.Forms.Impl.VectorLanes
/-- A source numbered 31 supplies zero. -/
def generalBits (g : Vector (BitVec 64) 31) (n : BitVec 5) : BitVec 64 :=
  if n.toNat = 31 then 0 else g[n.toNat]?.getD 0

theorem readGeneral_bits (r : Regs) (n : BitVec 5) (sz : ElemSize) :
    readGeneral sz n.toFin r = (generalBits r.gpr n).extractLsb' 0 sz.bits := by
  cases sz
  · rfl
  · rfl
  · rfl
  · change generalBits r.gpr n = (generalBits r.gpr n).extractLsb' 0 64
    simp

def dupG (g : Vector (BitVec 64) 31) (f : DupGeneral.Fields) : BitVec 128 :=
  let size := DupGeneral.selectedSize f.imm5
  let wide := f.q == 1#1
  (repeatElement (width := dataSize wide) (size.dupCount false wide)
    ((generalBits g f.rn).extractLsb' 0 size.bits)).zeroExtend 128

theorem dupG_value (r : Regs) (f : DupGeneral.Fields) :
    (DupGeneral.result f r).zeroExtend 128 = dupG r.gpr f := by
  have low (sz : ElemSize) : readGeneral sz (DupGeneral.src f) r = (generalBits r.gpr f.rn).extractLsb' 0 sz.bits := readGeneral_bits r f.rn sz
  simp only [DupGeneral.result, dupValue, Source.value, low, dupG, ElemSize.dupWidth]

theorem dupG_lane (g : Vector (BitVec 64) 31) (f : DupGeneral.Fields) (i : Nat)
    (hi : i < (DupGeneral.selectedSize f.imm5).dupCount false (f.q == 1#1)) :
    let b := (DupGeneral.selectedSize f.imm5).bits
    (dupG g f).extractLsb' (i * b) b = (generalBits g f.rn).extractLsb' 0 b := by
  let sz := DupGeneral.selectedSize f.imm5
  let wide := f.q == 1#1
  have pos : 0 < sz.bits := by cases sz <;> decide
  have fit : i * sz.bits + sz.bits ≤ dataSize wide := by
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right sz.bits hi) (Nat.div_mul_le_self (dataSize wide) sz.bits)
  have le : dataSize wide ≤ 128 := by cases wide <;> decide
  unfold dupG
  dsimp only
  rw [extendLane _ _ fit le]
  exact unpack (w := dataSize wide) (fun _ => (generalBits g f.rn).extractLsb' 0 sz.bits) pos i _ hi fit

theorem dupG_high (g : Vector (BitVec 64) 31) (f : DupGeneral.Fields) (h : f.q = 0) :
    (dupG g f).extractLsb' 64 64 = 0 := by
  unfold dupG
  apply narrow_high
  rw [h]
  decide

theorem selectedFit (sz : ElemSize) (m : BitVec 5) :
    sz.lane m * sz.bits + sz.bits ≤ ElemSize.indexedWidth m := by
  have hm := m.isLt
  cases sz <;> simp [ElemSize.lane, ElemSize.bits, ElemSize.indexedWidth, ElemSize.tag, dataSize] <;>
    split <;> omega

theorem indexedRead (s : State) (n : Fin 32) (sz : ElemSize) (m : BitVec 5) :
    element (IsaWitness.Forms.Impl.SimdReg.readV n (ElemSize.indexedWidth m) s.regs)
      (sz.lane m) sz.bits = (bank s n).extractLsb' (sz.lane m * sz.bits) sz.bits := by
  rw [elem _ _ (by cases sz <;> decide), indexedWidth_eq, readSlice]
  exact sliceLane _ _ (selectedFit sz m)

theorem otherRead (s : State) (n : Fin 32) (sz : ElemSize) (m : BitVec 4) :
    element (IsaWitness.Forms.Impl.SimdReg.readV n (ElemSize.otherWidth m) s.regs)
      (sz.otherLane m) sz.bits = (bank s n).extractLsb' (sz.otherLane m * sz.bits) sz.bits := by
  have fit : sz.otherLane m * sz.bits + sz.bits ≤ ElemSize.otherWidth m := by
    have hm := m.isLt
    cases sz <;> simp [ElemSize.otherLane, ElemSize.bits, ElemSize.otherWidth, ElemSize.tag, dataSize] <;>
      split <;> omega
  rw [elem _ _ (by cases sz <;> decide), ElemSize.otherWidth, readSlice]
  exact sliceLane _ _ fit

def dupV (v : Bank) (x : DupVector.Fields) : BitVec 128 :=
  let sz := DupVector.selectedSize x.imm5
  let wide := x.q == 1#1
  (repeatElement (width := dataSize wide) (sz.dupCount false wide)
    ((v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits)).zeroExtend 128

theorem dup_vector_program (x : DupVector.Fields) (h : DupVector.valid x.imm5 x.q = true) :
    DupVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4102] x.rd.toFin (DupVector.result x) := by
  simp only [DupVector.exec, h, ↓reduceIte]
  rfl

theorem dupV_value (s : State) (x : DupVector.Fields) :
    (DupVector.result x s.regs).zeroExtend 128 = dupV (bank s) x := by
  simp only [DupVector.result, dupValue, Source.value, indexedRead, dupV, ElemSize.dupWidth]
  rfl

theorem dupV_lane (v : Bank) (x : DupVector.Fields) (i : Nat)
    (hi : i < (DupVector.selectedSize x.imm5).dupCount false (x.q == 1#1)) :
    let sz := DupVector.selectedSize x.imm5
    (dupV v x).extractLsb' (i * sz.bits) sz.bits =
      (v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits := by
  let sz := DupVector.selectedSize x.imm5
  let wide := x.q == 1#1
  have pos : 0 < sz.bits := by cases sz <;> decide
  have fit : i * sz.bits + sz.bits ≤ dataSize wide := by
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right sz.bits hi) (Nat.div_mul_le_self (dataSize wide) sz.bits)
  have le : dataSize wide ≤ 128 := by cases wide <;> decide
  unfold dupV
  dsimp only
  rw [extendLane _ _ fit le]
  exact unpack (w := dataSize wide) (fun _ => (v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits) pos i _ hi fit

theorem dupV_high (v : Bank) (x : DupVector.Fields) (h : x.q = 0) :
    (dupV v x).extractLsb' 64 64 = 0 := by
  unfold dupV
  apply narrow_high
  rw [h]
  decide

theorem insertedLane (x : BitVec 128) (sz : ElemSize) (k i : Nat) (a : BitVec sz.bits)
    (fit : i * sz.bits + sz.bits ≤ 128) :
    (IsaWitness.Forms.Impl.VectorLanes.insert x k sz.bits a).extractLsb' (i * sz.bits) sz.bits =
      if i = k then a else x.extractLsb' (i * sz.bits) sz.bits := by
  have hb : 0 < sz.bits := by cases sz <;> decide
  split
  · subst k
    exact putHere _ _ _ hb fit
  next ne =>
    exact putOther _ _ _ _ hb ne fit

def insVectorV (v : Bank) (x : InsVector.Fields) : BitVec 128 :=
  let sz := InsVector.selectedSize x.imm5
  IsaWitness.Forms.Impl.VectorLanes.insert (v x.rd.toFin) (sz.lane x.imm5) sz.bits
    ((v x.rn.toFin).extractLsb' (sz.otherLane x.imm4 * sz.bits) sz.bits)

theorem insVector_program (x : InsVector.Fields) (h : InsVector.valid x.imm5 = true) :
    InsVector.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [] x.rd.toFin (InsVector.result x) := by
  simp only [InsVector.exec, h, ↓reduceIte]
  rfl

theorem insVectorV_value (s : State) (x : InsVector.Fields) :
    InsVector.result x s.regs = insVectorV (bank s) x := by
  simp only [InsVector.result, insValue, Source.value, InsVector.src, InsVector.dst, insVectorV]
  have full (n : Fin 32) : IsaWitness.Forms.Impl.SimdReg.readV n 128 s.regs =
      (bank s n).extractLsb' 0 128 := readSlice s n true
  rw [full]
  rw [show ∀ a : BitVec 128, a.extractLsb' 0 128 = a by intro a; simp]
  exact congrArg (fun a => IsaWitness.Forms.Impl.VectorLanes.insert (bank s x.rd.toFin)
    ((InsVector.selectedSize x.imm5).lane x.imm5) (InsVector.selectedSize x.imm5).bits a)
    (otherRead s x.rn.toFin _ x.imm4)

theorem insVectorV_lane (v : Bank) (x : InsVector.Fields) (i : Nat)
    (fit : i * (InsVector.selectedSize x.imm5).bits + (InsVector.selectedSize x.imm5).bits ≤ 128) :
    let sz := InsVector.selectedSize x.imm5
    (insVectorV v x).extractLsb' (i * sz.bits) sz.bits =
      if i = sz.lane x.imm5 then (v x.rn.toFin).extractLsb' (sz.otherLane x.imm4 * sz.bits) sz.bits
      else (v x.rd.toFin).extractLsb' (i * sz.bits) sz.bits :=
  insertedLane _ (InsVector.selectedSize x.imm5) _ _ _ fit

/-- Only the selected element survives in the scalar form. -/
def dupS (v : Bank) (x : DupScalar.Fields) : BitVec 128 :=
  let sz := DupScalar.selectedSize x.imm5
  ((v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits).zeroExtend 128

theorem dupS_value (s : State) (x : DupScalar.Fields) :
    (DupScalar.result x s.regs).zeroExtend 128 = dupS (bank s) x := by
  simp only [DupScalar.result, dupValue, Source.value, indexedRead, dupS, dupScalar_src,
    ElemSize.dupWidth, ElemSize.dupCount]
  generalize DupScalar.selectedSize x.imm5 = sz
  have pos : 0 < sz.bits := by cases sz <;> decide
  congr 1
  have one := (unpack (w := sz.bits) (fun _ => (bank s x.rn.toFin).extractLsb'
    (sz.lane x.imm5 * sz.bits) sz.bits) pos 0 1 (by decide) (by simp))
  rw [Nat.zero_mul, show ∀ y : BitVec sz.bits, y.extractLsb' 0 sz.bits = y by intro y; simp] at one
  simp only [ite_true, Nat.div_self pos]
  exact one

theorem dupS_lane (v : Bank) (x : DupScalar.Fields) :
    let sz := DupScalar.selectedSize x.imm5
    (dupS v x).extractLsb' 0 sz.bits =
      (v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits := by
  unfold dupS
  dsimp only
  generalize DupScalar.selectedSize x.imm5 = sz
  rw [extendLane _ 0 (by simp) (by cases sz <;> decide)]
  simp

theorem dupS_high (v : Bank) (x : DupScalar.Fields) : (dupS v x).extractLsb' 64 64 = 0 := by
  unfold dupS
  apply narrow_high
  cases DupScalar.selectedSize x.imm5 <;> decide

def insGeneralV (v : Bank) (g : Vector (BitVec 64) 31) (x : InsGeneral.Fields) : BitVec 128 :=
  let sz := InsGeneral.selectedSize x.imm5
  IsaWitness.Forms.Impl.VectorLanes.insert (v x.rd.toFin) (sz.lane x.imm5) sz.bits
    ((generalBits g x.rn).extractLsb' 0 sz.bits)

theorem insGeneral_program (x : InsGeneral.Fields) (h : InsGeneral.valid x.imm5 = true) :
    InsGeneral.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [] x.rd.toFin (InsGeneral.result x) := by
  simp only [InsGeneral.exec, h, ↓reduceIte]
  rfl

theorem insGeneralV_value (s : State) (x : InsGeneral.Fields) :
    InsGeneral.result x s.regs = insGeneralV (bank s) s.regs.gpr x := by
  simp only [InsGeneral.result, insValue, Source.value, InsGeneral.src, InsGeneral.dst, insGeneralV]
  have full (n : Fin 32) : IsaWitness.Forms.Impl.SimdReg.readV n 128 s.regs =
      (bank s n).extractLsb' 0 128 := readSlice s n true
  rw [full]
  rw [show ∀ a : BitVec 128, a.extractLsb' 0 128 = a by intro a; simp]
  exact congrArg (fun a => IsaWitness.Forms.Impl.VectorLanes.insert (bank s x.rd.toFin)
    ((InsGeneral.selectedSize x.imm5).lane x.imm5) (InsGeneral.selectedSize x.imm5).bits a)
    (readGeneral_bits s.regs x.rn _)

theorem insGeneralV_lane (v : Bank) (g : Vector (BitVec 64) 31) (x : InsGeneral.Fields) (i : Nat)
    (fit : i * (InsGeneral.selectedSize x.imm5).bits + (InsGeneral.selectedSize x.imm5).bits ≤ 128) :
    let sz := InsGeneral.selectedSize x.imm5
    (insGeneralV v g x).extractLsb' (i * sz.bits) sz.bits =
      if i = sz.lane x.imm5 then (generalBits g x.rn).extractLsb' 0 sz.bits
      else (v x.rd.toFin).extractLsb' (i * sz.bits) sz.bits :=
  insertedLane _ (InsGeneral.selectedSize x.imm5) _ _ _ fit

def umovX (v : Bank) (x : Umov.Fields) : BitVec 64 :=
  let sz := Umov.selectedSize x.imm5
  let a := (v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits
  (VectorTransfer.extend false a (moveWidth (x.q == 1#1))).zeroExtend 64

theorem umov_program (x : Umov.Fields) (h : Umov.valid x.imm5 x.q = true) :
    Umov.exec.prog x =
      let p := IsaWitness.Forms.Impl.GprResult.prog [] x.rd (Umov.result x)
      if (Umov.selectedSize x.imm5).lane x.imm5 = 0 then IsaWitness.Forms.Impl.SimdAccess.checkFpen p
      else IsaWitness.Forms.Impl.SimdAccess.checkAdvSimd p := by
  simp only [Umov.exec, h, ↓reduceIte]
  rfl

theorem umovX_value (s : State) (x : Umov.Fields) :
    Umov.result x s.regs = umovX (bank s) x := by
  simp only [Umov.result, moveValue, indexedRead, umovX]
  rfl

def smovX (v : Bank) (x : Smov.Fields) : BitVec 64 :=
  let sz := Smov.selectedSize x.imm5
  let a := (v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits
  (VectorTransfer.extend true a (moveWidth (x.q == 1#1))).zeroExtend 64

theorem smov_program (x : Smov.Fields) (h : Smov.valid x.imm5 x.q = true) :
    Smov.exec.prog x =
      let p := IsaWitness.Forms.Impl.GprResult.prog [] x.rd (Smov.result x)
      if (Smov.selectedSize x.imm5).lane x.imm5 = 0 then IsaWitness.Forms.Impl.SimdAccess.checkFpen p
      else IsaWitness.Forms.Impl.SimdAccess.checkAdvSimd p := by
  simp only [Smov.exec, h, ↓reduceIte]
  rfl

theorem smovX_value (s : State) (x : Smov.Fields) :
    Smov.result x s.regs = smovX (bank s) x := by
  simp only [Smov.result, moveValue, indexedRead, smovX]
  rfl

/-- The unsigned move widens the lane to the target width first. -/
theorem umovX_lane (v : Bank) (x : Umov.Fields) :
    let sz := Umov.selectedSize x.imm5
    umovX v x = (((v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits).zeroExtend
        (moveWidth (x.q == 1#1))).zeroExtend 64 := by rfl

/-- The signed move sign extends to W or X. A W write clears bits 32 to 63. -/
theorem smovX_lane (v : Bank) (x : Smov.Fields) :
    let sz := Smov.selectedSize x.imm5
    smovX v x = (((v x.rn.toFin).extractLsb' (sz.lane x.imm5 * sz.bits) sz.bits).signExtend
        (moveWidth (x.q == 1#1))).zeroExtend 64 := by
  dsimp only [smovX]
  cases h : x.q == 1#1 <;> rfl

private theorem upperZero {w n : Nat} (v : BitVec w) :
    (v.zeroExtend n).extractLsb' w (n - w) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

theorem umovX_high (v : Bank) (x : Umov.Fields) (h : x.q = 0) :
    (umovX v x).extractLsb' 32 32 = 0 := by
  rw [umovX_lane, h]
  exact upperZero (n := 64) (w := 32) _

theorem smovX_high (v : Bank) (x : Smov.Fields) (h : x.q = 0) :
    (smovX v x).extractLsb' 32 32 = 0 := by
  rw [smovX_lane, h]
  exact upperZero (n := 64) (w := 32) _

theorem dupS_above (v : Bank) (x : DupScalar.Fields) :
    let b := (DupScalar.selectedSize x.imm5).bits
    (dupS v x).extractLsb' b (128 - b) = 0 := by
  exact upperZero _

end IsaWitness.Release.Export.TwoRunSimdSteps
end
