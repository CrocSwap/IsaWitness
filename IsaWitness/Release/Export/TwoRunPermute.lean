/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Export.SailLib
import IsaWitness.Release.Export.TwoRunVectorLane
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! EXT, ZIP, UZP, TRN, REV16, REV32, REV64 and TBL, which reorder the bytes or elements of vector registers: which value each instruction writes, and that
the model's program writes it. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
open TwoRunVectorLane

open VectorLogical VectorArithmetic VectorPermute IsaWitness.Forms.Impl.VectorLanes
open VectorTransfer

private theorem joinBit {w : Nat} (a b : BitVec w) (i : Nat) :
    (joined a b).getLsbD i = if i < w then a.getLsbD i else b.getLsbD (i - w) := by
  unfold joined
  rw [Nat.mul_two, IsaWitness.ModelIface.Core.Export.sailLibLaws.castWidth_eq,
    BitVec.getLsbD_append]

/-- Byte i comes from N until the end of its active width, then from M. -/
theorem extV_lane (v : Bank) (x : Ext.Fields) (ok : Ext.inRange x = true)
    (i : Nat) (lt : i < dataSize (Ext.wide x) / 8) :
    (extV v x).extractLsb' (i * 8) 8 =
      if (x.imm4.toNat + i) * 8 < dataSize (Ext.wide x) then
        (v x.rn.toFin).extractLsb' ((x.imm4.toNat + i) * 8) 8
      else (v x.rm.toFin).extractLsb' ((x.imm4.toNat + i) * 8 - dataSize (Ext.wide x)) 8 := by
  have bound : x.imm4.toNat * 8 < dataSize (Ext.wide x) := by
    exact Nat.blt_eq.mp ok
  have width : dataSize (Ext.wide x) = 64 ∨ dataSize (Ext.wide x) = 128 := by
    cases Ext.wide x <;> decide
  unfold extV
  dsimp only
  split <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj <;>
    have inside : i * 8 + j < dataSize (Ext.wide x) := by omega
  · have low : x.imm4.toNat * 8 + (i * 8 + j) < dataSize (Ext.wide x) := by omega
    simp [joinBit, sliceV, Ext.offset, hj, inside, low, show i * 8 + j < 128 by omega]
    rw [show x.imm4.toNat * 8 + (i * 8 + j) = (x.imm4.toNat + i) * 8 + j by omega]
    rfl
  · have high : ¬ x.imm4.toNat * 8 + (i * 8 + j) < dataSize (Ext.wide x) := by omega
    have fit : x.imm4.toNat * 8 + (i * 8 + j) - dataSize (Ext.wide x) < dataSize (Ext.wide x) := by omega
    simp [joinBit, sliceV, Ext.offset, hj, inside, high, fit, show i * 8 + j < 128 by omega]
    rw [show x.imm4.toNat * 8 + (i * 8 + j) - dataSize (Ext.wide x) =
      (x.imm4.toNat + i) * 8 - dataSize (Ext.wide x) + j by omega]
    rfl

theorem extV_high (v : Bank) (x : Ext.Fields) (h : Ext.wide x = false) :
    (extV v x).extractLsb' 64 64 = 0 := by
  unfold extV
  dsimp only
  apply narrow_high
  rw [h]
  decide

theorem packedLane {wide : Bool} (l : Layout wide) (d : Nat → BitVec l.bits) (i : Nat)
    (lt : i < l.lanes) :
    ((packed l d).zeroExtend 128).extractLsb' (i * l.bits) l.bits = d i := by
  have hb : 0 < l.bits := by cases wide <;> cases l <;> decide
  have total : l.lanes * l.bits = dataSize wide := by cases wide <;> cases l <;> decide
  have fit := Nat.mul_le_mul_right l.bits lt
  rw [Nat.succ_mul, total] at fit
  rw [extendLane _ _ fit (by cases wide <;> decide)]
  exact unpack d hb i _ lt fit

def zip1V (v : Bank) (x : Zip1.Fields) : BitVec 128 :=
  match Zip1.geometry x with
  | none => 0
  | some l => (packed l (VectorPermute.pairLane true l false
        (sliceV v (Zip1.srcN x) (Zip1.wide x))
        (sliceV v (Zip1.srcM x) (Zip1.wide x)))).zeroExtend 128

theorem zip1_program (x : Zip1.Fields) (h : (Zip1.geometry x).isSome = true) :
    Zip1.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (Zip1.sites x) x.rd.toFin (Zip1.result x) := by
  simp only [Zip1.exec, h, ↓reduceIte]
  rfl

theorem zip1V_value (s : State) (x : Zip1.Fields) :
    (Zip1.result x s.regs).zeroExtend 128 = zip1V (bank s) x := by
  cases h : Zip1.geometry x <;>
    simp [zip1V, Zip1.result, h, VectorPermute.value, VectorPermute.math, readSlice]

theorem zip1V_lane (v : Bank) (x : Zip1.Fields) {l : Layout (Zip1.wide x)}
    (ok : Zip1.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (zip1V v x).extractLsb' (i * l.bits) l.bits =
      (if i % 2 = 0 then sliceV v (Zip1.srcN x) (Zip1.wide x)
       else sliceV v (Zip1.srcM x) (Zip1.wide x)).extractLsb'
        (sourceLane true l false (i/2) * l.bits) l.bits := by
  simp only [zip1V, ok]
  rw [packedLane _ _ _ lt]
  have pos : 0 < l.bits := (dims (.vector l)).1
  exact elem _ _ pos

theorem zip1V_high (v : Bank) (x : Zip1.Fields) (h : Zip1.wide x = false) :
    (zip1V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Zip1.wide x) ≤ 64 := by rw [h]; decide
  unfold zip1V
  cases Zip1.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def zip2V (v : Bank) (x : Zip2.Fields) : BitVec 128 :=
  match Zip2.geometry x with
  | none => 0
  | some l => (packed l (VectorPermute.pairLane true l true
        (sliceV v (Zip2.srcN x) (Zip2.wide x))
        (sliceV v (Zip2.srcM x) (Zip2.wide x)))).zeroExtend 128

theorem zip2_program (x : Zip2.Fields) (h : (Zip2.geometry x).isSome = true) :
    Zip2.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (Zip2.sites x) x.rd.toFin (Zip2.result x) := by
  simp only [Zip2.exec, h, ↓reduceIte]
  rfl

theorem zip2V_value (s : State) (x : Zip2.Fields) :
    (Zip2.result x s.regs).zeroExtend 128 = zip2V (bank s) x := by
  cases h : Zip2.geometry x <;>
    simp [zip2V, Zip2.result, h, VectorPermute.value, VectorPermute.math, readSlice]

theorem zip2V_lane (v : Bank) (x : Zip2.Fields) {l : Layout (Zip2.wide x)}
    (ok : Zip2.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (zip2V v x).extractLsb' (i * l.bits) l.bits =
      (if i % 2 = 0 then sliceV v (Zip2.srcN x) (Zip2.wide x)
       else sliceV v (Zip2.srcM x) (Zip2.wide x)).extractLsb'
        (sourceLane true l true (i/2) * l.bits) l.bits := by
  simp only [zip2V, ok]
  rw [packedLane _ _ _ lt]
  have pos : 0 < l.bits := (dims (.vector l)).1
  exact elem _ _ pos

theorem zip2V_high (v : Bank) (x : Zip2.Fields) (h : Zip2.wide x = false) :
    (zip2V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Zip2.wide x) ≤ 64 := by rw [h]; decide
  unfold zip2V
  cases Zip2.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def uzp1V (v : Bank) (x : Uzp1.Fields) : BitVec 128 :=
  match Uzp1.geometry x with
  | none => 0
  | some l => (packed l (unzipLane l false
        (sliceV v (Uzp1.srcN x) (Uzp1.wide x))
        (sliceV v (Uzp1.srcM x) (Uzp1.wide x)))).zeroExtend 128

theorem uzp1_program (x : Uzp1.Fields) (h : (Uzp1.geometry x).isSome = true) :
    Uzp1.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (Uzp1.sites x) x.rd.toFin (Uzp1.result x) := by
  simp only [Uzp1.exec, h, ↓reduceIte]
  rfl

theorem uzp1V_value (s : State) (x : Uzp1.Fields) :
    (Uzp1.result x s.regs).zeroExtend 128 = uzp1V (bank s) x := by
  cases h : Uzp1.geometry x <;>
    simp [uzp1V, Uzp1.result, h, VectorPermute.value, VectorPermute.math, readSlice]

theorem uzp1V_lane (v : Bank) (x : Uzp1.Fields) {l : Layout (Uzp1.wide x)}
    (ok : Uzp1.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (uzp1V v x).extractLsb' (i * l.bits) l.bits =
      (joined (sliceV v (Uzp1.srcN x) (Uzp1.wide x))
        (sliceV v (Uzp1.srcM x) (Uzp1.wide x))).extractLsb' ((2 * i + 0) * l.bits) l.bits := by
  simp only [uzp1V, ok]
  rw [packedLane _ _ _ lt]
  have pos : 0 < l.bits := (dims (.vector l)).1
  exact elem _ _ pos

theorem uzp1V_high (v : Bank) (x : Uzp1.Fields) (h : Uzp1.wide x = false) :
    (uzp1V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Uzp1.wide x) ≤ 64 := by rw [h]; decide
  unfold uzp1V
  cases Uzp1.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def uzp2V (v : Bank) (x : Uzp2.Fields) : BitVec 128 :=
  match Uzp2.geometry x with
  | none => 0
  | some l => (packed l (unzipLane l true
        (sliceV v (Uzp2.srcN x) (Uzp2.wide x))
        (sliceV v (Uzp2.srcM x) (Uzp2.wide x)))).zeroExtend 128

theorem uzp2_program (x : Uzp2.Fields) (h : (Uzp2.geometry x).isSome = true) :
    Uzp2.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (Uzp2.sites x) x.rd.toFin (Uzp2.result x) := by
  simp only [Uzp2.exec, h, ↓reduceIte]
  rfl

theorem uzp2V_value (s : State) (x : Uzp2.Fields) :
    (Uzp2.result x s.regs).zeroExtend 128 = uzp2V (bank s) x := by
  cases h : Uzp2.geometry x <;>
    simp [uzp2V, Uzp2.result, h, VectorPermute.value, VectorPermute.math, readSlice]

theorem uzp2V_lane (v : Bank) (x : Uzp2.Fields) {l : Layout (Uzp2.wide x)}
    (ok : Uzp2.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (uzp2V v x).extractLsb' (i * l.bits) l.bits =
      (joined (sliceV v (Uzp2.srcN x) (Uzp2.wide x))
        (sliceV v (Uzp2.srcM x) (Uzp2.wide x))).extractLsb' ((2 * i + 1) * l.bits) l.bits := by
  simp only [uzp2V, ok]
  rw [packedLane _ _ _ lt]
  have pos : 0 < l.bits := (dims (.vector l)).1
  exact elem _ _ pos

theorem uzp2V_high (v : Bank) (x : Uzp2.Fields) (h : Uzp2.wide x = false) :
    (uzp2V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Uzp2.wide x) ≤ 64 := by rw [h]; decide
  unfold uzp2V
  cases Uzp2.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def trn1V (v : Bank) (x : Trn1.Fields) : BitVec 128 :=
  match Trn1.geometry x with
  | none => 0
  | some l => (packed l (VectorPermute.pairLane false l false
        (sliceV v (Trn1.srcN x) (Trn1.wide x))
        (sliceV v (Trn1.srcM x) (Trn1.wide x)))).zeroExtend 128

theorem trn1_program (x : Trn1.Fields) (h : (Trn1.geometry x).isSome = true) :
    Trn1.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (Trn1.sites x) x.rd.toFin (Trn1.result x) := by
  simp only [Trn1.exec, h, ↓reduceIte]
  rfl

theorem trn1V_value (s : State) (x : Trn1.Fields) :
    (Trn1.result x s.regs).zeroExtend 128 = trn1V (bank s) x := by
  cases h : Trn1.geometry x <;>
    simp [trn1V, Trn1.result, h, VectorPermute.value, VectorPermute.math, readSlice]

theorem trn1V_lane (v : Bank) (x : Trn1.Fields) {l : Layout (Trn1.wide x)}
    (ok : Trn1.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (trn1V v x).extractLsb' (i * l.bits) l.bits =
      (if i % 2 = 0 then sliceV v (Trn1.srcN x) (Trn1.wide x)
       else sliceV v (Trn1.srcM x) (Trn1.wide x)).extractLsb'
        (sourceLane false l false (i/2) * l.bits) l.bits := by
  simp only [trn1V, ok]
  rw [packedLane _ _ _ lt]
  have pos : 0 < l.bits := (dims (.vector l)).1
  exact elem _ _ pos

theorem trn1V_high (v : Bank) (x : Trn1.Fields) (h : Trn1.wide x = false) :
    (trn1V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Trn1.wide x) ≤ 64 := by rw [h]; decide
  unfold trn1V
  cases Trn1.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

def trn2V (v : Bank) (x : Trn2.Fields) : BitVec 128 :=
  match Trn2.geometry x with
  | none => 0
  | some l => (packed l (VectorPermute.pairLane false l true
        (sliceV v (Trn2.srcN x) (Trn2.wide x))
        (sliceV v (Trn2.srcM x) (Trn2.wide x)))).zeroExtend 128

theorem trn2_program (x : Trn2.Fields) (h : (Trn2.geometry x).isSome = true) :
    Trn2.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog (Trn2.sites x) x.rd.toFin (Trn2.result x) := by
  simp only [Trn2.exec, h, ↓reduceIte]
  rfl

theorem trn2V_value (s : State) (x : Trn2.Fields) :
    (Trn2.result x s.regs).zeroExtend 128 = trn2V (bank s) x := by
  cases h : Trn2.geometry x <;>
    simp [trn2V, Trn2.result, h, VectorPermute.value, VectorPermute.math, readSlice]

theorem trn2V_lane (v : Bank) (x : Trn2.Fields) {l : Layout (Trn2.wide x)}
    (ok : Trn2.geometry x = some l) (i : Nat) (lt : i < l.lanes) :
    (trn2V v x).extractLsb' (i * l.bits) l.bits =
      (if i % 2 = 0 then sliceV v (Trn2.srcN x) (Trn2.wide x)
       else sliceV v (Trn2.srcM x) (Trn2.wide x)).extractLsb'
        (sourceLane false l true (i/2) * l.bits) l.bits := by
  simp only [trn2V, ok]
  rw [packedLane _ _ _ lt]
  have pos : 0 < l.bits := (dims (.vector l)).1
  exact elem _ _ pos

theorem trn2V_high (v : Bank) (x : Trn2.Fields) (h : Trn2.wide x = false) :
    (trn2V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Trn2.wide x) ≤ 64 := by rw [h]; decide
  unfold trn2V
  cases Trn2.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some l => exact narrow_high _ le

section
variable {kind : RevKind} {wide : Bool} (g : RevLayout kind wide)
variable (a : BitVec (dataSize wide))

private theorem revSkip (i : Nat) (fit : i * g.bits + g.bits ≤ dataSize wide)
    (s : List (Nat × Nat)) (missing : i ∉ s.map g.destination) (seed : BitVec (dataSize wide)) :
    (s.foldl (g.put a) seed).extractLsb' (i * g.bits) g.bits =
      seed.extractLsb' (i * g.bits) g.bits := by
  induction s generalizing seed with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at missing
    rw [List.foldl_cons, ih missing.2]
    exact putOther seed i (g.destination p) _ (by cases wide <;> cases g <;> decide) missing.1 fit

private theorem revSelect (p : Nat × Nat)
    (fit : g.destination p * g.bits + g.bits ≤ dataSize wide)
    (s : List (Nat × Nat)) (once : (s.map g.destination).Nodup) (mem : p ∈ s)
    (seed : BitVec (dataSize wide)) :
    (s.foldl (g.put a) seed).extractLsb' (g.destination p * g.bits) g.bits =
      element a (g.source p) g.bits := by
  induction s generalizing seed with
  | nil => cases mem
  | cons q qs ih =>
    rw [List.map_cons, List.nodup_cons] at once
    rw [List.foldl_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [revSkip g a _ fit qs once.1]
      exact putHere _ _ _ (by cases wide <;> cases g <;> decide) fit
    · exact ih once.2 tail _

theorem reversedLane (v : BitVec 128) (c k : Nat) (hc : c < g.containers) (hk : k < g.group) :
    ((g.compute (v.extractLsb' 0 (dataSize wide))).zeroExtend 128).extractLsb'
      ((c * g.group + (g.group - 1 - k)) * g.bits) g.bits =
      v.extractLsb' ((c * g.group + k) * g.bits) g.bits := by
  let p := (c,k)
  have mem : p ∈ g.schedule := by
    apply List.mem_flatMap.mpr
    exact ⟨c, by simp [hc], List.mem_map.mpr ⟨k, by simp [hk], rfl⟩⟩
  have checked : (g.schedule.map g.destination).Nodup ∧
      ∀ q ∈ g.schedule, g.destination q * g.bits + g.bits ≤ dataSize wide ∧
        g.source q * g.bits + g.bits ≤ dataSize wide := by
    cases wide <;> cases g <;> decide +kernel
  obtain ⟨fit, src⟩ := checked.2 p mem
  change ((g.compute _).zeroExtend 128).extractLsb' (g.destination p * g.bits) g.bits =
    v.extractLsb' (g.source p * g.bits) g.bits
  rw [extendLane _ _ fit (by cases wide <;> decide), RevLayout.compute,
    revSelect g _ p fit _ checked.1 mem, elem _ _ (by cases wide <;> cases g <;> decide)]
  exact sliceLane _ _ src

end

def rev16V (v : Bank) (x : Rev16.Fields) : BitVec 128 :=
  match Rev16.geometry x with
  | none => 0
  | some g => (g.compute (sliceV v (Rev16.src x) (Rev16.wide x))).zeroExtend 128

theorem rev16_program (x : Rev16.Fields) (h : (Rev16.geometry x).isSome = true) :
    Rev16.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4737,4738] x.rd.toFin (Rev16.result x) := by
  simp only [Rev16.exec, h, ↓reduceIte]
  rfl

theorem rev16V_value (s : State) (x : Rev16.Fields) :
    (Rev16.result x s.regs).zeroExtend 128 = rev16V (bank s) x := by
  cases h : Rev16.geometry x <;> simp [rev16V, Rev16.result, h, revValue, readSlice]

theorem rev16V_lane (v : Bank) (x : Rev16.Fields) {g : RevLayout .half (Rev16.wide x)}
    (ok : Rev16.geometry x = some g) (c k : Nat) (hc : c < g.containers) (hk : k < g.group) :
    (rev16V v x).extractLsb' ((c * g.group + (g.group - 1 - k)) * g.bits) g.bits =
      (v x.rn.toFin).extractLsb' ((c * g.group + k) * g.bits) g.bits := by
  simp only [rev16V, ok]
  exact reversedLane g (v x.rn.toFin) c k hc hk

theorem rev16V_high (v : Bank) (x : Rev16.Fields) (h : Rev16.wide x = false) :
    (rev16V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Rev16.wide x) ≤ 64 := by rw [h]; decide
  unfold rev16V
  cases Rev16.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

def rev32V (v : Bank) (x : Rev32.Fields) : BitVec 128 :=
  match Rev32.geometry x with
  | none => 0
  | some g => (g.compute (sliceV v (Rev32.src x) (Rev32.wide x))).zeroExtend 128

theorem rev32_program (x : Rev32.Fields) (h : (Rev32.geometry x).isSome = true) :
    Rev32.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4737,4738] x.rd.toFin (Rev32.result x) := by
  simp only [Rev32.exec, h, ↓reduceIte]
  rfl

theorem rev32V_value (s : State) (x : Rev32.Fields) :
    (Rev32.result x s.regs).zeroExtend 128 = rev32V (bank s) x := by
  cases h : Rev32.geometry x <;> simp [rev32V, Rev32.result, h, revValue, readSlice]

theorem rev32V_lane (v : Bank) (x : Rev32.Fields) {g : RevLayout .word (Rev32.wide x)}
    (ok : Rev32.geometry x = some g) (c k : Nat) (hc : c < g.containers) (hk : k < g.group) :
    (rev32V v x).extractLsb' ((c * g.group + (g.group - 1 - k)) * g.bits) g.bits =
      (v x.rn.toFin).extractLsb' ((c * g.group + k) * g.bits) g.bits := by
  simp only [rev32V, ok]
  exact reversedLane g (v x.rn.toFin) c k hc hk

theorem rev32V_high (v : Bank) (x : Rev32.Fields) (h : Rev32.wide x = false) :
    (rev32V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Rev32.wide x) ≤ 64 := by rw [h]; decide
  unfold rev32V
  cases Rev32.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

def rev64V (v : Bank) (x : Rev64.Fields) : BitVec 128 :=
  match Rev64.geometry x with
  | none => 0
  | some g => (g.compute (sliceV v (Rev64.src x) (Rev64.wide x))).zeroExtend 128

theorem rev64_program (x : Rev64.Fields) (h : (Rev64.geometry x).isSome = true) :
    Rev64.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [4737,4738] x.rd.toFin (Rev64.result x) := by
  simp only [Rev64.exec, h, ↓reduceIte]
  rfl

theorem rev64V_value (s : State) (x : Rev64.Fields) :
    (Rev64.result x s.regs).zeroExtend 128 = rev64V (bank s) x := by
  cases h : Rev64.geometry x <;> simp [rev64V, Rev64.result, h, revValue, readSlice]

theorem rev64V_lane (v : Bank) (x : Rev64.Fields) {g : RevLayout .double (Rev64.wide x)}
    (ok : Rev64.geometry x = some g) (c k : Nat) (hc : c < g.containers) (hk : k < g.group) :
    (rev64V v x).extractLsb' ((c * g.group + (g.group - 1 - k)) * g.bits) g.bits =
      (v x.rn.toFin).extractLsb' ((c * g.group + k) * g.bits) g.bits := by
  simp only [rev64V, ok]
  exact reversedLane g (v x.rn.toFin) c k hc hk

theorem rev64V_high (v : Bank) (x : Rev64.Fields) (h : Rev64.wide x = false) :
    (rev64V v x).extractLsb' 64 64 = 0 := by
  have le : dataSize (Rev64.wide x) ≤ 64 := by rw [h]; decide
  unfold rev64V
  cases Rev64.geometry x with
  | none => exact BitVec.extractLsb'_zero
  | some g => exact narrow_high _ le

/-- The next table register wraps at V31. Read all sources before writing. -/
def tableWalk (v : Bank) (base : Fin 32) (regs count : Nat) : Fin 32 × BitVec (128 * regs) :=
  (List.range' 0 count).foldl (fun h i =>
    (nextReg h.1, IsaWitness.Forms.Impl.VectorLanes.insert h.2 i 128 (v h.1))) (base, 0)

private theorem walkNext (v : Bank) (base : Fin 32) (regs count : Nat) :
    (tableWalk v base regs count).1.val = (base.val + count) % 32 := by
  induction count with
  | zero => exact (Nat.mod_eq_of_lt base.isLt).symm
  | succ n ih =>
    unfold tableWalk at *
    rw [List.range'_1_concat, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change ((tableWalk v base regs n).1.val + 1) % 32 = _
    have prev : (tableWalk v base regs n).1.val = (base.val + n) % 32 := ih
    rw [prev, Nat.mod_add_mod, Nat.add_assoc]

private theorem walkSlot (v : Bank) (base : Fin 32) (regs count i : Nat)
    (lt : i < count) (fit : i < regs) :
    (tableWalk v base regs count).2.extractLsb' (i * 128) 128 =
      v ⟨(base.val + i) % 32, Nat.mod_lt _ (by decide)⟩ := by
  have inside : i * 128 + 128 ≤ 128 * regs := by omega
  induction count with
  | zero => omega
  | succ n ih =>
    unfold tableWalk
    rw [List.range'_1_concat, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | rfl
    · rw [putLater _ _ _ _ (by decide) h inside]
      exact ih h
    · rw [putHere _ _ _ (by decide) inside]
      exact congrArg v (Fin.ext (walkNext v base regs i))

private theorem walkByte (v : Bank) (base : Fin 32) (regs j : Nat) (lt : j < 16 * regs) :
    (tableWalk v base regs regs).2.extractLsb' (j * 8) 8 =
      (v ⟨(base.val + j / 16) % 32, Nat.mod_lt _ (by decide)⟩).extractLsb' (j % 16 * 8) 8 := by
  rw [← walkSlot v base regs regs (j / 16) (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [hk, show j % 16 * 8 + k < 128 by omega,
    show j / 16 * 128 + (j % 16 * 8 + k) = j * 8 + k by omega]

/-- The lookup fold starts from zero. Skipping an out-of-range index leaves that byte zero. -/
private theorem lookupByte {regs w : Nat} (table : BitVec (128 * regs)) (indices : BitVec w)
    (count i : Nat) (fit : i * 8 + 8 ≤ w) :
    ((List.range' 0 count).foldl (lookupStep table indices) (0, 0)).2.extractLsb' (i * 8) 8 =
      if i < count ∧ (indices.extractLsb' (i * 8) 8).toNat < 16 * regs then
        table.extractLsb' ((indices.extractLsb' (i * 8) 8).toNat * 8) 8 else 0 := by
  induction count with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, Nat.zero_add, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [lookupStep, elem _ _ (show 0 < 8 by decide)]
    by_cases eq : i = n
    · subst n
      split
      · rw [putHere _ _ _ (by decide) fit, ite_eq_left (by omega)]
      · rw [ih, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have same : i < n + 1 ↔ i < n := by omega
      split
      · rw [putOther _ _ _ _ (by decide) eq fit, ih]
        simp only [same]
      · rw [ih]
        simp only [same]

def tblV (v : Bank) (x : Tbl.Fields) : BitVec 128 :=
  let t := (tableWalk v (Tbl.base x) (Tbl.registers x) (Tbl.registers x)).2
  let indices := sliceV v (Tbl.indices x) (Tbl.wide x)
  ((List.range' 0 (byteCount (Tbl.wide x))).foldl (lookupStep t indices) (0, 0)).2.zeroExtend 128

theorem tbl_program (x : Tbl.Fields) :
    Tbl.exec.prog x = IsaWitness.Forms.Impl.VectorResult.prog [5019] x.rd.toFin (Tbl.result x) := by
  rfl

theorem tblV_value (s : State) (x : Tbl.Fields) :
    (Tbl.result x s.regs).zeroExtend 128 = tblV (bank s) x := by
  simp only [Tbl.result, tableValue, readSlice, ite_true, tblV]
  rfl

/-- Each unsigned index addresses one byte of a circular list of one to four
registers. Indices beyond the table give zero, including for a nonzero old D. -/
theorem tblV_lane (v : Bank) (x : Tbl.Fields) (i : Nat) (lt : i < byteCount (Tbl.wide x)) :
    (tblV v x).extractLsb' (i * 8) 8 =
      let j := ((v x.rm.toFin).extractLsb' (i * 8) 8).toNat
      if j < 16 * (x.len.toNat + 1) then
        (v ⟨(x.rn.toNat + j / 16) % 32, Nat.mod_lt _ (by decide)⟩).extractLsb' (j % 16 * 8) 8
      else 0 := by
  have fit : i * 8 + 8 ≤ dataSize (Tbl.wide x) := by unfold byteCount at lt; omega
  unfold tblV
  dsimp only
  rw [extendLane _ _ fit (by cases Tbl.wide x <;> decide), lookupByte _ _ _ _ fit]
  simp only [lt, true_and, sliceV, sliceLane _ _ fit]
  change (if ((v x.rm.toFin).extractLsb' (i * 8) 8).toNat < 16 * (x.len.toNat + 1) then _ else _) = _
  split
  · exact walkByte _ _ _ _ (by assumption)
  · rfl

theorem tblV_high (v : Bank) (x : Tbl.Fields) (h : Tbl.wide x = false) :
    (tblV v x).extractLsb' 64 64 = 0 := by
  unfold tblV
  dsimp only
  apply narrow_high
  rw [h]
  decide

end IsaWitness.Release.Export.TwoRunSimdSteps
end
