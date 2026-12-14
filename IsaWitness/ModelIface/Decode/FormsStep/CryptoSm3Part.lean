/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-! # `FormsStep` for `Crypto` SM3 part/ss1 (3 forms: PARTW1, PARTW2, SS1; D1005) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoSm3Part

def mix (word : BitVec 32) : BitVec 32 :=
  word ^^^ rotateLeft word 15 ^^^ rotateLeft word 23

private theorem getWordInsert (old : BitVec 128) (word : BitVec 32) (lo i : Nat) (hi : i < 128) :
    (Sail.BitVec.updateSubrange' old lo 32 word).getLsbD i =
      if lo ≤ i ∧ i < lo + 32 then word.getLsbD (i - lo) else old.getLsbD i := by
  simp only [Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases h0 : i < lo
  · have hn : ¬ lo ≤ i := by omega
    simp [h0, hn]
  by_cases h1 : i < lo + 32
  · have h2 : lo ≤ i := by omega
    have h3 : i - lo < 32 := by omega
    have h4 : i - lo < 128 := by omega
    simp [h0, h1, h2, h3, h4]
  · have h2 : ¬ i - lo < 32 := by omega
    have hb : word.getLsbD (i - lo) = false := by
      rw [BitVec.getLsbD_eq_getMsbD]; simp [h2]
    simp [h0, h1, h2, hb]

theorem replaceWords (seed : BitVec 128) (w0 w1 w2 w3 : BitVec 32) :
    Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange
        (Sail.BitVec.updateSubrange seed 31 0 w0) 63 32 w1) 95 64 w2)
      127 96 w3 = ((w3 +++ w2) +++ w1) +++ w0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Sail.BitVec.updateSubrange, Nat.reduceAdd, Nat.reduceSub, getWordInsert _ _ _ _ hi]
  have appendLsb {n m : Nat} (a : BitVec n) (b : BitVec m) (j : Nat) :
      (BitVec.append a b).getLsbD j = if j < m then b.getLsbD j else a.getLsbD (j - m) :=
    BitVec.getLsbD_append
  change _ = BitVec.getLsbD (BitVec.append (BitVec.append (BitVec.append w3 w2) w1) w0) i
  simp only [appendLsb]
  by_cases h0 : i < 32
  · simp only [ite_eq_left h0, ite_eq_left (show 0 ≤ i ∧ i < 0 + 32 by omega),
      ite_eq_right (show ¬ (32 ≤ i ∧ i < 32 + 32) by omega),
      ite_eq_right (show ¬ (64 ≤ i ∧ i < 64 + 32) by omega),
      ite_eq_right (show ¬ (96 ≤ i ∧ i < 96 + 32) by omega), Nat.sub_zero]
  by_cases h1 : i < 64
  · simp only [ite_eq_right h0, ite_eq_left (show i - 32 < 32 by omega),
      ite_eq_left (show 32 ≤ i ∧ i < 32 + 32 by omega),
      ite_eq_right (show ¬ (64 ≤ i ∧ i < 64 + 32) by omega),
      ite_eq_right (show ¬ (96 ≤ i ∧ i < 96 + 32) by omega)]
  by_cases h2 : i < 96
  · simp only [ite_eq_right h0, ite_eq_right (show ¬ i - 32 < 32 by omega),
      ite_eq_left (show i - 32 - 32 < 32 by omega),
      ite_eq_left (show 64 ≤ i ∧ i < 64 + 32 by omega),
      ite_eq_right (show ¬ (96 ≤ i ∧ i < 96 + 32) by omega)]
    rw [show i - 32 - 32 = i - 64 by omega]
  · simp only [ite_eq_right h0, ite_eq_right (show ¬ i - 32 < 32 by omega),
      ite_eq_right (show ¬ i - 32 - 32 < 32 by omega),
      ite_eq_left (show 96 ≤ i ∧ i < 96 + 32 by omega)]
    rw [show i - 32 - 32 - 32 = i - 96 by omega]

private theorem full128 (x : BitVec 128) : Sail.BitVec.extractLsb x 127 0 = x :=
  BitVec.extractLsb'_eq_self

private theorem overwrite128 (old x : BitVec 128) : Sail.BitVec.updateSubrange old 127 0 x = x := by
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

private theorem upperWord (x : BitVec 128) (w : BitVec 32) :
    Sail.BitVec.updateSubrange x 127 96 w = w +++ Sail.BitVec.extractLsb x 95 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have appendLsb : (BitVec.append w (Sail.BitVec.extractLsb x 95 0)).getLsbD i =
      if i < 96 then (Sail.BitVec.extractLsb x 95 0).getLsbD i
      else w.getLsbD (i - 96) := BitVec.getLsbD_append
  change (Sail.BitVec.updateSubrange' x 96 32 w).getLsbD i =
    (BitVec.append w (Sail.BitVec.extractLsb x 95 0)).getLsbD i
  simp only [getWordInsert _ _ _ _ bound, appendLsb]
  by_cases hlo : i < 96
  · simp only [ite_eq_left hlo, ite_eq_right (show ¬ (96 ≤ i ∧ i < 96 + 32) by omega)]
    change _ = (BitVec.extractLsb' 0 96 x).getLsbD i
    simp [BitVec.getLsbD_extractLsb', hlo]
  · simp only [ite_eq_right hlo, ite_eq_left (show 96 ≤ i ∧ i < 96 + 32 by omega)]

private theorem lowerWords (x : BitVec 128) (w : BitVec 96) :
    Sail.BitVec.updateSubrange x 95 0 w = Sail.BitVec.extractLsb x 127 96 +++ w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have appendLsb : (BitVec.append (Sail.BitVec.extractLsb x 127 96) w).getLsbD i =
      if i < 96 then w.getLsbD i
      else (Sail.BitVec.extractLsb x 127 96).getLsbD (i - 96) := BitVec.getLsbD_append
  change (Sail.BitVec.updateSubrange' x 0 96 w).getLsbD i =
    (BitVec.append (Sail.BitVec.extractLsb x 127 96) w).getLsbD i
  simp only [Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, bound, appendLsb, Nat.not_lt_zero, Bool.false_or, Bool.true_and,
    Nat.sub_zero]
  by_cases hlo : i < 96
  · simp [hlo]
  · have noWord : w.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getMsbD]; simp [hlo]
    have index : 96 + (i - 96) = i := by omega
    have high : i - 96 < 32 := by omega
    change _ = if i < 96 then _ else (BitVec.extractLsb' 96 32 x).getLsbD (i - 96)
    simp [hlo, noWord, BitVec.getLsbD_extractLsb', index, high, Nat.add_comm]

private theorem upperExtract (high : BitVec 32) (low : BitVec 96) :
    Sail.BitVec.extractLsb (high +++ low) 127 96 = high :=
  BitVec.extractLsb'_append_eq_left

def wordAt {w : Nat} (v : BitVec w) (lane : Nat) : BitVec 32 := v.extractLsb' (lane * 32) 32

def setWord (v : BitVec 128) (lane : Nat) (word : BitVec 32) : BitVec 128 :=
  Sail.BitVec.updateSubrange' v (lane * 32) 32 word

private theorem setWord_last (v : BitVec 128) (lane : Nat) (a b : BitVec 32) :
    Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' v (lane * 32) 32 a)
      (lane * 32) 32 b = Sail.BitVec.updateSubrange' v (lane * 32) 32 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getWordInsert _ _ _ _ hi]
  split <;> simp_all

private theorem wordAt_set (v : BitVec 128) (read write : Nat) (x : BitVec 32) (bound : read < 4) :
    wordAt (setWord v write x) read = if read = write then x else wordAt v read := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb : read * 32 + i < 128 := by omega
  simp only [wordAt, setWord, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    getWordInsert _ _ _ _ hb]
  by_cases eq : read = write
  · subst write
    have inRange : read * 32 ≤ read * 32 + i ∧ read * 32 + i < read * 32 + 32 := by omega
    simp only [ite_eq_left inRange, Nat.add_sub_cancel_left, ↓reduceIte]
  · have outside : ¬ (write * 32 ≤ read * 32 + i ∧ read * 32 + i < write * 32 + 32) := by omega
    simp only [ite_eq_right outside, ite_eq_right eq, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and]

private theorem wordAt_lower {high : BitVec 32} {low : BitVec 96} (i : Nat) (bound : i < 3) :
    wordAt (high +++ low) i = wordAt low i :=
  BitVec.extractLsb'_append_eq_of_add_le (by omega)

private theorem setWords (v : BitVec 128) (a b c d : BitVec 32) :
    setWord (setWord (setWord (setWord v 0 a) 1 b) 2 c) 3 d = d +++ c +++ b +++ a :=
  replaceWords v a b c d

private theorem bind_ok {α β : Type} {compute : SailM α} {s t : State} {x : α}
    (next : α → SailM β) (h : compute s = .ok x t) :
    EStateM.bind compute next s = next x t := by
  simp only [EStateM.bind, h]

private theorem draw128 (site : Nat) (s : State) :
    ((do (undefined_bitvector_at (← occLabel site) 128)) : SailM (BitVec 128)) s =
      .ok (oracleChoiceSource.chooseAt (Primitive.bitvector 128) (nextLabel site s)
        (bumpState site s).choiceState) (bumpState site s) := rfl

-- SM3SS1
def ss1Math (Vm Vn Va : BitVec 128) : BitVec 128 :=
  let sum := rotateLeft (Sail.BitVec.extractLsb Vn 127 96) 12 +
    Sail.BitVec.extractLsb Vm 127 96 + Sail.BitVec.extractLsb Va 127 96
  rotateLeft sum 7 +++ (0 : BitVec 96)

def ss1Value (n m a : Fin 32) (r : Regs) : BitVec 128 :=
  ss1Math (readV m 128 r) (readV n 128 r) (readV a 128 r)

private def ss1Store (d : Fin 32) (Vm Vn Va result : BitVec 128) : SailM Unit := do
  let w__0 ← ((do (ROL (Sail.BitVec.extractLsb Vn 127 96) 12)) : SailM (BitVec 32))
  let w__1 ← ((do
    (ROL ((Sail.BitVec.castWidth (m := 32) (w__0 + (Sail.BitVec.castWidth (m := 32)
      (Sail.BitVec.extractLsb Vm 127 96)))) + (Sail.BitVec.castWidth (m := 32)
      (Sail.BitVec.extractLsb Va 127 96))) 7)) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result 127 96 w__1) : BitVec 128)
  let result : BitVec 128 := Sail.BitVec.updateSubrange result 95 0 (Zeros (n := 96))
  V_set d.val 128 result

private theorem ss1Store_run (d : Fin 32) (Vm Vn Va result : BitVec 128) (s : State) :
    ss1Store d Vm Vn Va result s = V_set d.val 128 (ss1Math Vm Vn Va) s := by
  have rotate (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold ss1Store
  apply Eq.trans (bind_ok _ (rotate 12 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 7 (by decide) _))
  let v := rotateLeft
    (rotateLeft (Sail.BitVec.extractLsb Vn 127 96) 12 + Sail.BitVec.extractLsb Vm 127 96 +
      Sail.BitVec.extractLsb Va 127 96) 7
  have hp : Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange result 127 96 v) 95 0
      (Zeros (n := 96)) = v +++ (0 : BitVec 96) := by
    have zero : Zeros (n := 96) = 0 := by decide
    rw [lowerWords, upperWord, upperExtract, zero]
  exact congrArg (fun x => V_set d.val 128 x s) hp

private def ss1Model (d n m a : Fin 32) : SailM Unit := do
  AArch64_CheckFPAdvSIMDEnabled ()
  let Vm ← V_read m.val 128
  let Vn ← V_read n.val 128
  let Va ← V_read a.val 128
  let result ← ((do (undefined_bitvector_at (← occLabel 4811) 128)) : SailM (BitVec 128))
  ss1Store d Vm Vn Va result

private theorem ss1Model_run (d n m a : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm3_sm3ss1 a.val d.val m.val n.val)
      [4811] d (ss1Value n m a) := by
  change VectorResult.ResultEquation (ss1Model d n m a) [4811] d (ss1Value n m a)
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  unfold ss1Model
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    apply Eq.trans (bind_ok _ hc)
    apply Eq.trans (bind_ok _ (r128 m u))
    apply Eq.trans (bind_ok _ (r128 n u))
    apply Eq.trans (bind_ok _ (r128 a u))
    apply Eq.trans (bind_ok _ (draw128 4811 u))
    exact ss1Store_run d (readV m 128 u.regs) (readV n 128 u.regs) (readV a 128 u.regs) _ _

-- SM3PARTW2
def partw2Math (Vm Vn Vd : BitVec 128) : BitVec 128 :=
  let lanes := rotateLeft (Sail.BitVec.extractLsb Vm 127 96) 7 +++
    rotateLeft (Sail.BitVec.extractLsb Vm 95 64) 7 +++
    rotateLeft (Sail.BitVec.extractLsb Vm 63 32) 7 +++
    rotateLeft (Sail.BitVec.extractLsb Vm 31 0) 7
  let tmp := Vn ^^^ lanes
  let result := Vd ^^^ tmp
  let delta := mix (rotateLeft (Sail.BitVec.extractLsb tmp 31 0) 15)
  (Sail.BitVec.extractLsb result 127 96 ^^^ delta) +++ Sail.BitVec.extractLsb result 95 0

def partw2Value (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  partw2Math (readV m 128 r) (readV n 128 r) (readV d 128 r)

private def partw2Store (d : Fin 32) (Vm Vn Vd result tmp : BitVec 128) : SailM Unit := do
  let w__0 ← ((do (ROL (Sail.BitVec.extractLsb Vm 127 96) 7)) : SailM (BitVec 32))
  let w__1 ← ((do (ROL (Sail.BitVec.extractLsb Vm 95 64) 7)) : SailM (BitVec 32))
  let w__2 ← ((do (ROL (Sail.BitVec.extractLsb Vm 63 32) 7)) : SailM (BitVec 32))
  let w__3 ← ((do (ROL (Sail.BitVec.extractLsb Vm 31 0) 7)) : SailM (BitVec 32))
  let tmp := ((Sail.BitVec.updateSubrange tmp 127 0
    (Vn ^^^ (((w__0 +++ w__1) +++ w__2) +++ w__3))) : BitVec 128)
  let result : BitVec 128 := Sail.BitVec.updateSubrange result 127 0
    ((Sail.BitVec.castWidth (m := 128) (Sail.BitVec.extractLsb Vd 127 0)) ^^^
      (Sail.BitVec.castWidth (m := 128) (Sail.BitVec.extractLsb tmp 127 0)))
  let tmp2 ← ((do (ROL (Sail.BitVec.extractLsb tmp 31 0) 15)) : SailM (BitVec 32))
  let w__4 ← ((do (ROL tmp2 15)) : SailM (BitVec 32))
  let w__5 ← ((do (ROL tmp2 23)) : SailM (BitVec 32))
  let tmp2 : BitVec 32 := (tmp2 ^^^ w__4) ^^^ w__5
  let result : BitVec 128 := Sail.BitVec.updateSubrange result 127 96
    ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb result 127 96)) ^^^ tmp2)
  V_set d.val 128 result

private theorem partw2Store_run (d : Fin 32) (Vm Vn Vd result tmp : BitVec 128) (s : State) :
    partw2Store d Vm Vn Vd result tmp s = V_set d.val 128 (partw2Math Vm Vn Vd) s := by
  have rotate (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold partw2Store
  apply Eq.trans (bind_ok _ (rotate 7 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 7 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 7 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 7 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 15 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 15 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 23 (by decide) _))
  apply congrArg (fun v => V_set d.val 128 v s)
  simp only [partw2Math, Sail.BitVec.castWidth_eq, overwrite128, full128, upperWord, mix]

private def partw2Model (d n m : Fin 32) : SailM Unit := do
  AArch64_CheckFPAdvSIMDEnabled ()
  let Vm ← V_read m.val 128
  let Vn ← V_read n.val 128
  let Vd ← V_read d.val 128
  let result ← ((do (undefined_bitvector_at (← occLabel 4809) 128)) : SailM (BitVec 128))
  let tmp ← ((do (undefined_bitvector_at (← occLabel 4810) 128)) : SailM (BitVec 128))
  partw2Store d Vm Vn Vd result tmp

private theorem partw2Model_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm3_sm3partw2 d.val m.val n.val)
      [4809, 4810] d (partw2Value d n m) := by
  change VectorResult.ResultEquation (partw2Model d n m) [4809, 4810] d (partw2Value d n m)
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  unfold partw2Model
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    apply Eq.trans (bind_ok _ hc)
    apply Eq.trans (bind_ok _ (r128 m u))
    apply Eq.trans (bind_ok _ (r128 n u))
    apply Eq.trans (bind_ok _ (r128 d u))
    apply Eq.trans (bind_ok _ (draw128 4809 u))
    apply Eq.trans (bind_ok _ (draw128 4810 (bumpState 4809 u)))
    exact partw2Store_run d (readV m 128 u.regs) (readV n 128 u.regs) (readV d 128 u.regs) _ _ _

-- SM3PARTW1
def partw1Low (d n m : BitVec 128) : BitVec 96 :=
  Sail.BitVec.extractLsb (d ^^^ n) 95 0 ^^^
    (rotateLeft (wordAt m 3) 15 +++ rotateLeft (wordAt m 2) 15 +++ rotateLeft (wordAt m 1) 15)

def partw1Top (d n : BitVec 128) (word0 : BitVec 32) : BitVec 32 :=
  wordAt (d ^^^ n) 3 ^^^ rotateLeft word0 15

def partw1Math (d n m : BitVec 128) : BitVec 128 :=
  let low := partw1Low d n m
  let a := mix (wordAt low 0)
  let b := mix (wordAt low 1)
  let c := mix (wordAt low 2)
  mix (partw1Top d n a) +++ c +++ b +++ a

def partw1Step (d n : BitVec 128) (i : Nat) (v : BitVec 128) : BitVec 128 :=
  let seeded := if i = 3 then setWord v 3 (partw1Top d n (wordAt v 0)) else v
  setWord seeded i (mix (wordAt seeded i))

private def pw1Step (Vd Vn : BitVec 128) (i : Int) (result : BitVec 128) :
    SailM (ForInStep (BitVec 128)) := do
  let result ← ((do
    if ((i == 3) : Bool) then
      (do
        let w__3 ← ((do (ROL (Sail.BitVec.extractLsb result 31 0) 15)) : SailM (BitVec 32))
        let result := ((Sail.BitVec.updateSubrange result 127 96
          ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb (Vd ^^^ Vn) 127 96)) ^^^
            w__3)) : BitVec 128)
        pure result)
    else pure result) : SailM (BitVec 128))
  let w__4 ← ((do ((Sail.BitVec.castWidth) <$> (ROL
    (Sail.BitVec.extractLsb result (Sail.Int.toNatChecked ((32 *i i) +i 31))
      (Sail.Int.toNatChecked (32 *i i))) 15))) : SailM (BitVec 32))
  let w__5 ← ((do ((Sail.BitVec.castWidth) <$> (ROL
    (Sail.BitVec.extractLsb result (Sail.Int.toNatChecked ((32 *i i) +i 31))
      (Sail.Int.toNatChecked (32 *i i))) 23))) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result
    (Sail.Int.toNatChecked ((32 *i i) +i 31)) (Sail.Int.toNatChecked (32 *i i))
    (Sail.BitVec.castWidth ((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      (Sail.BitVec.extractLsb result (Sail.Int.toNatChecked ((32 *i i) +i 31))
        (Sail.Int.toNatChecked (32 *i i)))) ^^^ w__4)) ^^^ w__5))) : BitVec 128)
  pure (.yield result)

private theorem pw1Step_run (d n : BitVec 128) (i : Nat) (bound : i < 4)
    (r : BitVec 128) (s : State) : pw1Step d n i r s = .ok (.yield (partw1Step d n i r)) s := by
  have rot15 (x : BitVec 32) : ROL x 15 s = .ok (rotateLeft x 15) s :=
    rotateLeft_run x 15 (by decide) s
  have rot23 (x : BitVec 32) : ROL x 23 s = .ok (rotateLeft x 23) s :=
    rotateLeft_run x 23 (by decide) s
  have lanes : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases lanes with rfl | rfl | rfl | rfl <;>
    simp only [pw1Step, partw1Step, partw1Top, mix, wordAt, setWord, Sail.BitVec.updateSubrange,
      bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map, rot15, rot23,
      Sail.BitVec.castWidth_eq, BitVec.reduceBEq, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
      Int.reduceOfNat, Int.reduceMul, Int.reduceAdd, Sail.Int.toNatChecked, Int.toNatChecked,
      Int.reduceLE, ↓reduceIte, Bool.false_eq_true] <;> rfl

private def pw1Loop (Vd Vn result : BitVec 128) : SailM (BitVec 128) :=
  ((do
    let loop_i_lower : Nat := 0
    let loop_i_upper : Nat := 3
    (do
      let mut loop_vars := result
      for i in [loop_i_lower:loop_i_upper:1]i do
        let result := loop_vars
        loop_vars ← do
          let result ← ((do
            if ((i == 3) : Bool) then
              (do
                let w__3 ← ((do (ROL (Sail.BitVec.extractLsb result 31 0) 15)) :
                  SailM (BitVec 32))
                let result := ((Sail.BitVec.updateSubrange result 127 96
                  ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb (Vd ^^^ Vn) 127 96)) ^^^
                    w__3)) : BitVec 128)
                pure result)
            else pure result) : SailM (BitVec 128))
          let w__4 ← ((do ((Sail.BitVec.castWidth) <$> (ROL
            (Sail.BitVec.extractLsb result (Sail.Int.toNatChecked ((32 *i i) +i 31))
              (Sail.Int.toNatChecked (32 *i i))) 15))) : SailM (BitVec 32))
          let w__5 ← ((do ((Sail.BitVec.castWidth) <$> (ROL
            (Sail.BitVec.extractLsb result (Sail.Int.toNatChecked ((32 *i i) +i 31))
              (Sail.Int.toNatChecked (32 *i i))) 23))) : SailM (BitVec 32))
          let result := ((Sail.BitVec.updateSubrange result
            (Sail.Int.toNatChecked ((32 *i i) +i 31)) (Sail.Int.toNatChecked (32 *i i))
            (Sail.BitVec.castWidth ((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth
              (m := 32) (Sail.BitVec.extractLsb result (Sail.Int.toNatChecked ((32 *i i) +i 31))
                (Sail.Int.toNatChecked (32 *i i)))) ^^^ w__4)) ^^^ w__5))) : BitVec 128)
          pure result
      pure loop_vars)) : SailM (BitVec 128))

private theorem pw1Loop_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (d n r : BitVec 128) (s : State) :
    pw1Loop d n r s = .ok ((List.range' 0 4).foldl (fun v i => partw1Step d n i v) r) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) r (pw1Step d n)) (fun v => pure v) s = _
  simp only [EStateM.bind, rangeFold_run 4 _ _ _ _ (fun i hi acc => pw1Step_run d n i hi acc s),
    pure, EStateM.pure]

private theorem pw1Loop_value (d n m seed : BitVec 128) :
    ((List.range' 0 4).foldl (fun v i => partw1Step d n i v)
      (Sail.BitVec.updateSubrange seed 95 0 (partw1Low d n m))) = partw1Math d n m := by
  let low := partw1Low d n m
  let base : BitVec 128 := Sail.BitVec.extractLsb seed 127 96 +++ low
  rw [lowerWords]
  change List.foldl (fun v i => partw1Step d n i v) base [0, 1, 2, 3] = _
  have r0 (v : BitVec 128) (w : Nat) (x : BitVec 32) := wordAt_set v 0 w x (by decide)
  have r1 (v : BitVec 128) (w : Nat) (x : BitVec 32) := wordAt_set v 1 w x (by decide)
  have r2 (v : BitVec 128) (w : Nat) (x : BitVec 32) := wordAt_set v 2 w x (by decide)
  have r3 (v : BitVec 128) (w : Nat) (x : BitVec 32) := wordAt_set v 3 w x (by decide)
  have b0 : wordAt base 0 = wordAt low 0 := wordAt_lower 0 (by decide)
  have b1 : wordAt base 1 = wordAt low 1 := wordAt_lower 1 (by decide)
  have b2 : wordAt base 2 = wordAt low 2 := wordAt_lower 2 (by decide)
  have last (v : BitVec 128) (x y : BitVec 32) : setWord (setWord v 3 x) 3 y = setWord v 3 y :=
    setWord_last v 3 x y
  simp (config := { decide := true }) only [List.foldl_cons, List.foldl_nil, partw1Step,
    r0, r1, r2, r3, b0, b1, b2, ↓reduceIte, last]
  exact setWords _ _ _ _ _

private def pw1Store (d : Fin 32) (Vd Vn Vm result : BitVec 128) : SailM Unit := do
  let w__0 ← ((do (ROL (Sail.BitVec.extractLsb Vm 127 96) 15)) : SailM (BitVec 32))
  let w__1 ← ((do (ROL (Sail.BitVec.extractLsb Vm 95 64) 15)) : SailM (BitVec 32))
  let w__2 ← ((do (ROL (Sail.BitVec.extractLsb Vm 63 32) 15)) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result 95 0
    ((Sail.BitVec.castWidth (m := 96) (Sail.BitVec.extractLsb (Vd ^^^ Vn) 95 0)) ^^^
      ((w__0 +++ w__1) +++ w__2))) : BitVec 128)
  let result ← pw1Loop Vd Vn result
  V_set d.val 128 result

private theorem pw1Store_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (d : Fin 32) (vd vn vm seed : BitVec 128) (s : State) :
    pw1Store d vd vn vm seed s = V_set d.val 128 (partw1Math vd vn vm) s := by
  have rotate (x : BitVec 32) : ROL x 15 s = .ok (rotateLeft x 15) s :=
    rotateLeft_run x 15 (by decide) s
  unfold pw1Store
  apply Eq.trans (bind_ok _ (rotate _))
  apply Eq.trans (bind_ok _ (rotate _))
  apply Eq.trans (bind_ok _ (rotate _))
  change EStateM.bind (pw1Loop vd vn (Sail.BitVec.updateSubrange seed 95 0 (partw1Low vd vn vm)))
    (fun v => V_set d.val 128 v) s = _
  exact (bind_ok _ (pw1Loop_run _ _ _ _)).trans
    (congrArg (fun v => V_set d.val 128 v s) (pw1Loop_value vd vn vm seed))

def partw1Value (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  partw1Math (readV d 128 r) (readV n 128 r) (readV m 128 r)

private def pw1Model (d n m : Fin 32) : SailM Unit := do
  AArch64_CheckFPAdvSIMDEnabled ()
  let mVal ← V_read m.val 128
  let nVal ← V_read n.val 128
  let dVal ← V_read d.val 128
  let seed ← ((do (undefined_bitvector_at (← occLabel 4808) 128)) : SailM (BitVec 128))
  pw1Store d dVal nVal mVal seed

private theorem partw1Model_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm3_sm3partw1 d.val m.val n.val)
      [4808] d (partw1Value d n m) := by
  change VectorResult.ResultEquation (pw1Model d n m) [4808] d (partw1Value d n m)
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  unfold pw1Model
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    apply Eq.trans (bind_ok _ hc)
    apply Eq.trans (bind_ok _ (r128 m u))
    apply Eq.trans (bind_ok _ (r128 n u))
    apply Eq.trans (bind_ok _ (r128 d u))
    apply Eq.trans (bind_ok _ (draw128 4808 u))
    exact pw1Store_run d _ _ _ _ _

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

theorem step_sm3partw1 [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1 =
      Form.value Form.sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM3)
            (VectorResult.prog [4808] ⟨rd.toNat, rd.isLt⟩
              (partw1Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (partw1Model_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨26, by change 26 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, HaveSM3Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sm3partw2 {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2 =
      Form.value Form.sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM3)
            (VectorResult.prog [4809, 4810] ⟨rd.toNat, rd.isLt⟩
              (partw2Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (partw2Model_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨27, by change 27 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, HaveSM3Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sm3ss1 {real : Type} [Sail.SailReal real]
    (rm ra rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1 =
      Form.value Form.sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1)
    (hrm : fld word 16 5 = rm) (hra : fld word 10 5 = ra)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM3)
            (VectorResult.prog [4811] ⟨rd.toNat, rd.isLt⟩
              (ss1Value ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (ss1Model_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨28, by change 28 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1
      (fld word 0 5) (fld word 5 5) (fld word 10 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hra, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, HaveSM3Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoSm3Part
