/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-! # `FormsStep` for `Crypto` SHA256 (4 forms: SHA256H, SHA256H2, SHA256SU0, SHA256SU1; D1005) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoSha256

abbrev HashState := BitVec 128 × BitVec 128
abbrev HashAcc := BitVec 32 × BitVec 32 × BitVec 32 × HashState
abbrev ScheduleAcc := BitVec 32 × BitVec 128

def round (w : BitVec 128) (lane : Nat) (xy : HashState) : HashAcc :=
  let (x, y) := xy
  let chs : BitVec 32 :=
    SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32)
      (Sail.BitVec.extractLsb y 95 64)
  let maj : BitVec 32 :=
    SHAmajority (Sail.BitVec.extractLsb x 31 0) (Sail.BitVec.extractLsb x 63 32)
      (Sail.BitVec.extractLsb x 95 64)
  let w__0 := element w lane 32
  let t :=
    (((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb y 127 96)) +
        (SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0)))) + chs)) + w__0) : BitVec 32)
  let x : BitVec 128 :=
    Sail.BitVec.updateSubrange x 127 96
      (t + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb x 127 96)))
  let y : BitVec 128 :=
    Sail.BitVec.updateSubrange y 127 96
      ((t + (SHAhashSIGMA0 (Sail.BitVec.extractLsb x 31 0))) + maj)
  let split_vec := rotateLeft (y +++ x) 32
  let y : BitVec 128 := Sail.BitVec.extractLsb split_vec 255 128
  let x : BitVec 128 := Sail.BitVec.extractLsb split_vec 127 0
  (chs, maj, t, x, y)

private def modelRound (w : BitVec 128) (e : Int) (acc : HashAcc) :
    SailM (ForInStep HashAcc) := do
  let (_, _, _, x, y) := acc
  let chs : BitVec 32 :=
    SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32)
      (Sail.BitVec.extractLsb y 95 64)
  let maj : BitVec 32 :=
    SHAmajority (Sail.BitVec.extractLsb x 31 0) (Sail.BitVec.extractLsb x 63 32)
      (Sail.BitVec.extractLsb x 95 64)
  let w__0 ← ((do (Elem_read w e 32)) : SailM (BitVec 32))
  let t :=
    (((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb y 127 96)) +
        (SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0)))) + chs)) + w__0) : BitVec 32)
  let x : BitVec 128 :=
    Sail.BitVec.updateSubrange x 127 96
      (t + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb x 127 96)))
  let y : BitVec 128 :=
    Sail.BitVec.updateSubrange y 127 96
      ((t + (SHAhashSIGMA0 (Sail.BitVec.extractLsb x 31 0))) + maj)
  let split_vec ← ((do (ROL (y +++ x) 32)) : SailM (BitVec (128 + 128)))
  let y : BitVec 128 := Sail.BitVec.extractLsb split_vec 255 128
  let x : BitVec 128 := Sail.BitVec.extractLsb split_vec 127 0
  pure (.yield (chs, maj, t, x, y))

private theorem modelRound_run (w : BitVec 128) (lane : Nat) (hl : lane < 4)
    (acc : HashAcc) (s : State) :
    modelRound w lane acc s = .ok (.yield (round w lane acc.2.2.2)) s := by
  obtain ⟨chs, maj, t, x, y⟩ := acc
  have hsize : (lane + 1) * 32 ≤ 128 := by omega
  have hrot (a : BitVec 256) : ROL a 32 s = .ok (rotateLeft a 32) s :=
    rotateLeft_run a 32 (by decide) s
  simp [modelRound, round, element_run w lane 32 hsize, hrot,
    bind, EStateM.bind, pure, EStateM.pure]

private def modelLoop (w x y : BitVec 128) (chs maj t : BitVec 32) : SailM HashAcc :=
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := 3
    (do
      let mut loop_vars := (chs, maj, t, x, y)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (chs, maj, t, x, y) := loop_vars
        loop_vars ← do
          let chs : BitVec 32 :=
            SHAchoose (Sail.BitVec.extractLsb y 31 0) (Sail.BitVec.extractLsb y 63 32)
              (Sail.BitVec.extractLsb y 95 64)
          let maj : BitVec 32 :=
            SHAmajority (Sail.BitVec.extractLsb x 31 0) (Sail.BitVec.extractLsb x 63 32)
              (Sail.BitVec.extractLsb x 95 64)
          let w__0 ← ((do (Elem_read w e 32)) : SailM (BitVec 32))
          let t :=
            (((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
              ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb y 127 96)) +
                (SHAhashSIGMA1 (Sail.BitVec.extractLsb y 31 0)))) + chs)) + w__0) : BitVec 32)
          let x : BitVec 128 :=
            Sail.BitVec.updateSubrange x 127 96
              (t + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb x 127 96)))
          let y : BitVec 128 :=
            Sail.BitVec.updateSubrange y 127 96
              ((t + (SHAhashSIGMA0 (Sail.BitVec.extractLsb x 31 0))) + maj)
          let split_vec ← ((do (ROL (y +++ x) 32)) : SailM (BitVec (128 + 128)))
          let y : BitVec 128 := Sail.BitVec.extractLsb split_vec 255 128
          let x : BitVec 128 := Sail.BitVec.extractLsb split_vec 127 0
          (pure ((chs, maj, t, x, y)))
      (pure loop_vars))) :
    SailM ((BitVec 32) × (BitVec 32) × (BitVec 32) × (BitVec 128) × (BitVec 128)))

private theorem modelLoop_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (w x y : BitVec 128) (chs maj t : BitVec 32) (s : State) :
    modelLoop w x y chs maj t s =
      .ok ((List.range' 0 4).foldl (fun (acc : HashAcc) lane => round w lane acc.2.2.2)
        (chs, maj, t, x, y)) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) (chs, maj, t, x, y) (modelRound w))
    (fun a => pure a) s = _
  simp only [EStateM.bind, rangeFold_run 4 _ _ _ _ (fun i hi acc => modelRound_run w i hi acc s),
    pure, EStateM.pure]

private theorem loop_value (w : BitVec 128) (xs : List Nat) (chs maj t : BitVec 32)
    (xy : HashState) :
    (xs.foldl (fun (acc : HashAcc) lane => round w lane acc.2.2.2) (chs, maj, t, xy)).2.2.2 =
      xs.foldl (fun acc lane => (round w lane acc).2.2.2) xy := by
  induction xs generalizing chs maj t xy with
  | nil => rfl
  | cons lane rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨c', m', t', xy'⟩ := round w lane xy
    exact ih c' m' t' xy'

def hash (x y w : BitVec 128) (first : Bool) : BitVec 128 :=
  let xy := (List.range' 0 4).foldl (fun acc lane => (round w lane acc).2.2.2) (x, y)
  if first then xy.1 else xy.2

private theorem hash_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (x y w : BitVec 128) (first : Bool) (s : State) :
    SHA256hash x y w first s =
      .ok (hash x y w first) (BtiStep.bumpsState [790, 791, 792] s) := by
  change (do
    let chs ← undefined_bitvector_at (← occLabel 790) 32
    let maj ← undefined_bitvector_at (← occLabel 791) 32
    let t ← undefined_bitvector_at (← occLabel 792) 32
    let acc ← modelLoop w x y chs maj t
    pure (if first then acc.2.2.2.1 else acc.2.2.2.2)) s = _
  simp [bind, EStateM.bind, pure, EStateM.pure, occLabel_run, PreSail.undefined_bitvector_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, modelLoop_run, loop_value,
    hash, BtiStep.bumpsState]

def small0 (a : BitVec 32) : BitVec 32 := ROR a 7 ^^^ ROR a 18 ^^^ (a >>> 3)
def small1 (a : BitVec 32) : BitVec 32 := ROR a 17 ^^^ ROR a 19 ^^^ (a >>> 10)
def pack (a b c d : BitVec 32) : BitVec 128 := d +++ c +++ b +++ a

def su0Word (operand1 T : BitVec 128) (lane : Nat) : BitVec 32 :=
  small0 (element T lane 32) + element operand1 lane 32

def su1lowWord (operand1 T0 : BitVec 128) (T1 : BitVec 64) (lane : Nat) : BitVec 32 :=
  small1 (element T1 lane 32) + element operand1 lane 32 + element T0 lane 32

def su1highWord (operand1 T0 : BitVec 128) (T1 : BitVec 64) (lane : Nat) : BitVec 32 :=
  small1 (element T1 (lane - 2) 32) + element operand1 lane 32 + element T0 lane 32

def schedule0 (d n : BitVec 128) : BitVec 128 :=
  let t := Sail.BitVec.extractLsb n 31 0 +++ Sail.BitVec.extractLsb d 127 32
  pack (su0Word d t 0) (su0Word d t 1) (su0Word d t 2) (su0Word d t 3)

def schedule1 (d n m : BitVec 128) : BitVec 128 :=
  let t0 := Sail.BitVec.extractLsb m 31 0 +++ Sail.BitVec.extractLsb n 127 32
  let t1 := Sail.BitVec.extractLsb m 127 64
  let a := su1lowWord d t0 t1 0
  let b := su1lowWord d t0 t1 1
  let low : BitVec 64 := b +++ a
  pack a b (su1highWord d t0 low 2) (su1highWord d t0 low 3)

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
      rw [BitVec.getLsbD_eq_getMsbD]
      simp [h2]
    simp [h0, h1, h2, hb]

private theorem pack_words (seed : BitVec 128) (a b c d : BitVec 32) :
    insert (insert (insert (insert seed 0 32 a) 1 32 b) 2 32 c) 3 32 d = pack a b c d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange'
    (Sail.BitVec.updateSubrange' seed 0 32 a) 32 32 b) 64 32 c) 96 32 d).getLsbD i =
    (BitVec.append (BitVec.append (BitVec.append d c) b) a).getLsbD i
  have appendLsb {n m : Nat} (u : BitVec n) (v : BitVec m) (j : Nat) :
      (BitVec.append u v).getLsbD j = if j < m then v.getLsbD j else u.getLsbD (j - m) :=
    BitVec.getLsbD_append
  simp only [getWordInsert _ _ _ _ hi, appendLsb]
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

private theorem lowWords (seed : BitVec 128) (a b : BitVec 32) :
    Sail.BitVec.extractLsb (insert (insert seed 0 32 a) 1 32 b) 63 0 = b +++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi128 : i < 128 := by omega
  have appendLsb : (BitVec.append b a).getLsbD i =
      if i < 32 then a.getLsbD i else b.getLsbD (i - 32) := BitVec.getLsbD_append
  change (BitVec.extractLsb' 0 64
    (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' seed 0 32 a) 32 32 b)).getLsbD i =
    (BitVec.append b a).getLsbD i
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
    Nat.add_zero, getWordInsert _ _ _ _ hi128, appendLsb]
  by_cases hlo : i < 32
  · simp only [ite_eq_left hlo, ite_eq_left (show 0 ≤ i ∧ i < 0 + 32 by omega),
      ite_eq_right (show ¬ 32 ≤ i by omega), and_true, Nat.sub_zero]
  · simp only [ite_eq_right hlo, ite_eq_left (show 32 ≤ i by omega), and_true]

def hashSites : List Nat := [4786, 790, 791, 792]
def schedule0Sites : List Nat := [4787, 4788]
def schedule1Sites : List Nat := [4789, 4790]

def hashValue (first : Bool) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  let a := readV d 128 r
  let b := readV n 128 r
  let w := readV m 128 r
  if first then hash a b w true else hash b a w false

def schedule0Value (d n : Fin 32) (r : Regs) : BitVec 128 :=
  schedule0 (readV d 128 r) (readV n 128 r)

def schedule1Value (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  schedule1 (readV d 128 r) (readV n 128 r) (readV m 128 r)

private theorem hashModel_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (first : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash d.val m.val n.val first)
      hashSites d (hashValue first d n m) := by
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash, bind, EStateM.bind, checked]
  | ok _ u =>
    cases first <;>
      simp [execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash, bind, EStateM.bind, checked,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
        MonadStateOf.get, EStateM.get, pure, EStateM.pure, r128, hash_run, hashValue, hashSites,
        BtiStep.bumpsState, regs]

private def su0Round (operand1 T : BitVec 128) (e : Int) (acc : ScheduleAcc) :
    SailM (ForInStep ScheduleAcc) := do
  let (_, result) := acc
  let w__0 ← ((do (Elem_read T e 32)) : SailM (BitVec 32))
  let elt := (w__0 : BitVec 32)
  let elt : BitVec 32 := ((ROR elt 7) ^^^ (ROR elt 18)) ^^^ (elt >>> 3)
  let w__1 ← ((do (Elem_read operand1 e 32)) : SailM (BitVec 32))
  let w__2 ← ((do (Elem_set result e 32 (elt + w__1))) : SailM (BitVec 128))
  pure (.yield (elt, w__2))

private theorem su0Round_run (operand1 T : BitVec 128) (lane : Nat) (hhi : lane < 4)
    (acc : ScheduleAcc) (s : State) :
    su0Round operand1 T lane acc s =
      .ok (.yield (small0 (element T lane 32),
        insert acc.2 lane 32 (su0Word operand1 T lane))) s := by
  obtain ⟨_, result⟩ := acc
  have hword : (lane + 1) * 32 ≤ 128 := by omega
  simp [su0Round, su0Word, small0, bind, EStateM.bind, pure, EStateM.pure,
    element_run T lane 32 hword, element_run operand1 lane 32 hword, insert_run _ lane 32 _ hword]

private def su0Loop (operand1 T : BitVec 128) (elt : BitVec 32) (result : BitVec 128) :
    SailM ScheduleAcc :=
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := 3
    (do
      let mut loop_vars := (elt, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (elt, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do (Elem_read T e 32)) : SailM (BitVec 32))
          let elt := (w__0 : BitVec 32)
          let elt : BitVec 32 := ((ROR elt 7) ^^^ (ROR elt 18)) ^^^ (elt >>> 3)
          let w__1 ← ((do (Elem_read operand1 e 32)) : SailM (BitVec 32))
          let w__2 ← ((do (Elem_set result e 32 (elt + w__1))) : SailM (BitVec 128))
          pure (elt, w__2)
      pure loop_vars)) : SailM ((BitVec 32) × (BitVec 128)))

private theorem su0Loop_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (operand1 T : BitVec 128) (elt : BitVec 32) (result : BitVec 128) (s : State) :
    su0Loop operand1 T elt result s =
      .ok ((List.range' 0 4).foldl (fun (acc : ScheduleAcc) lane =>
        (small0 (element T lane 32), insert acc.2 lane 32 (su0Word operand1 T lane)))
        (elt, result)) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) (elt, result) (su0Round operand1 T))
    (fun a => pure a) s = _
  simp only [EStateM.bind,
    rangeFold_run 4 _ _ _ _ (fun i hi acc => su0Round_run operand1 T i hi acc s),
    pure, EStateM.pure]

private def su1lowRound (operand1 T0 : BitVec 128) (T1 : BitVec 64) (e : Int)
    (acc : ScheduleAcc) : SailM (ForInStep ScheduleAcc) := do
  let (_, result) := acc
  let w__0 ← ((do (Elem_read T1 e 32)) : SailM (BitVec 32))
  let elt := (w__0 : BitVec 32)
  let elt : BitVec 32 := ((ROR elt 17) ^^^ (ROR elt 19)) ^^^ (elt >>> 10)
  let w__1 ← ((do (Elem_read operand1 e 32)) : SailM (BitVec 32))
  let w__2 ← ((do (Elem_read T0 e 32)) : SailM (BitVec 32))
  let elt := (((elt + w__1) + w__2) : BitVec 32)
  let w__3 ← ((do (Elem_set result e 32 elt)) : SailM (BitVec 128))
  pure (.yield (elt, w__3))

private theorem su1lowRound_run (operand1 T0 : BitVec 128) (T1 : BitVec 64) (lane : Nat)
    (hhi : lane < 2) (acc : ScheduleAcc) (s : State) :
    su1lowRound operand1 T0 T1 lane acc s =
      .ok (.yield (su1lowWord operand1 T0 T1 lane,
        insert acc.2 lane 32 (su1lowWord operand1 T0 T1 lane))) s := by
  obtain ⟨_, result⟩ := acc
  have hword : (lane + 1) * 32 ≤ 128 := by omega
  have hfirst : (lane + 1) * 32 ≤ 64 := by omega
  simp [su1lowRound, su1lowWord, small1, bind, EStateM.bind, pure, EStateM.pure,
    element_run T1 lane 32 hfirst, element_run operand1 lane 32 hword,
    element_run T0 lane 32 hword, insert_run _ lane 32 _ hword]

private def su1lowLoop (operand1 T0 : BitVec 128) (T1 : BitVec 64) (elt : BitVec 32)
    (result : BitVec 128) : SailM ScheduleAcc :=
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := 1
    (do
      let mut loop_vars := (elt, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (elt, result) := loop_vars
        loop_vars ← do
          let w__0 ← ((do (Elem_read T1 e 32)) : SailM (BitVec 32))
          let elt := (w__0 : BitVec 32)
          let elt : BitVec 32 := ((ROR elt 17) ^^^ (ROR elt 19)) ^^^ (elt >>> 10)
          let w__1 ← ((do (Elem_read operand1 e 32)) : SailM (BitVec 32))
          let w__2 ← ((do (Elem_read T0 e 32)) : SailM (BitVec 32))
          let elt := (((elt + w__1) + w__2) : BitVec 32)
          let w__3 ← ((do (Elem_set result e 32 elt)) : SailM (BitVec 128))
          pure (elt, w__3)
      pure loop_vars)) : SailM ((BitVec 32) × (BitVec 128)))

private theorem su1lowLoop_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (operand1 T0 : BitVec 128) (T1 : BitVec 64) (elt : BitVec 32) (result : BitVec 128)
    (s : State) :
    su1lowLoop operand1 T0 T1 elt result s =
      .ok ((List.range' 0 2).foldl (fun (acc : ScheduleAcc) lane =>
        (su1lowWord operand1 T0 T1 lane, insert acc.2 lane 32 (su1lowWord operand1 T0 T1 lane)))
        (elt, result)) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 2) (elt, result) (su1lowRound operand1 T0 T1))
    (fun a => pure a) s = _
  simp only [EStateM.bind,
    rangeFold_run 2 _ _ _ _ (fun i hi acc => su1lowRound_run operand1 T0 T1 i hi acc s),
    pure, EStateM.pure]

private def su1highLoop (operand1 T0 : BitVec 128) (T1 : BitVec 64) (elt : BitVec 32)
    (result : BitVec 128) : SailM ScheduleAcc :=
  ((do
    let loop_e_lower : Nat := 2
    let loop_e_upper : Nat := 3
    (do
      let mut loop_vars := (elt, result)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (elt, result) := loop_vars
        loop_vars ← do
          let w__4 ← ((do (Elem_read T1 (e -i 2) 32)) : SailM (BitVec 32))
          let elt := (w__4 : BitVec 32)
          let elt : BitVec 32 := ((ROR elt 17) ^^^ (ROR elt 19)) ^^^ (elt >>> 10)
          let w__5 ← ((do (Elem_read operand1 e 32)) : SailM (BitVec 32))
          let w__6 ← ((do (Elem_read T0 e 32)) : SailM (BitVec 32))
          let elt := (((elt + w__5) + w__6) : BitVec 32)
          let w__7 ← ((do (Elem_set result e 32 elt)) : SailM (BitVec 128))
          pure (elt, w__7)
      pure loop_vars)) : SailM ((BitVec 32) × (BitVec 128)))

private theorem su1highLoop_run (operand1 T0 : BitVec 128) (T1 : BitVec 64)
    (elt : BitVec 32) (result : BitVec 128) (s : State) :
    su1highLoop operand1 T0 T1 elt result s =
      .ok (su1highWord operand1 T0 T1 3,
        insert (insert result 2 32 (su1highWord operand1 T0 T1 2)) 3 32
          (su1highWord operand1 T0 T1 3)) s := by
  have h2 : ((2 : Nat) : Int) = 2 := rfl
  have e64_0 : Elem_read T1 (0 : Int) 32 s = .ok (element T1 0 32) s :=
    element_run T1 0 32 (by decide) s
  have e64_1 : Elem_read T1 (1 : Int) 32 s = .ok (element T1 1 32) s :=
    element_run T1 1 32 (by decide) s
  have eR2 (v : BitVec 128) : Elem_read v (2 : Int) 32 s = .ok (element v 2 32) s :=
    element_run v 2 32 (by decide) s
  have eR3 (v : BitVec 128) : Elem_read v (3 : Int) 32 s = .ok (element v 3 32) s :=
    element_run v 3 32 (by decide) s
  have eS2 (v : BitVec 128) (x : BitVec 32) :
      Elem_set v (2 : Int) 32 x s = .ok (insert v 2 32 x) s := insert_run v 2 32 x (by decide) s
  have eS3 (v : BitVec 128) (x : BitVec 32) :
      Elem_set v (3 : Int) 32 x s = .ok (insert v 3 32 x) s := insert_run v 3 32 x (by decide) s
  unfold su1highLoop
  simp (config := { decide := true }) only [forIn, instForInOfForIn', forIn',
    IntRange.instForIn'IntInferInstanceMembershipOfMonad, IntRange.forIn',
    IntRange.forIn'.loop.eq_1, Membership.mem, IntRange.instMemIntRange,
    Int.reduceAdd, Int.reduceSub, Int.reduceLE, Int.reduceLT, Int.reduceGT, Int.emod_one,
    and_true, true_and, false_and, ↓reduceIte, ↓reduceDIte, bind, EStateM.bind, pure, EStateM.pure,
    h2, e64_0, e64_1, eR2, eR3, eS2, eS3, su1highWord, small1]

private theorem schedule0Model_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (d n : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 d.val n.val)
      schedule0Sites d (schedule0Value d n) := by
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let a ← V_read d.val 128
    let b ← V_read n.val 128
    let seed ← undefined_bitvector_at (← occLabel 4787) 128
    let elt ← undefined_bitvector_at (← occLabel 4788) 32
    let out ← su0Loop a (Sail.BitVec.extractLsb b 31 0 +++ Sail.BitVec.extractLsb a 127 32) elt seed
    V_set d.val 128 out.2) s = _
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, checked]
  | ok _ u =>
    simp only [bind, EStateM.bind, checked, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, su0Loop_run,
      schedule0Value, schedule0, schedule0Sites, BtiStep.bumpsState,
      List.range', List.foldl_cons, List.foldl_nil]
    rw [pack_words]

private theorem schedule1Model_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 d.val m.val n.val)
      schedule1Sites d (schedule1Value d n m) := by
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let a ← V_read d.val 128
    let b ← V_read n.val 128
    let c ← V_read m.val 128
    let seed ← undefined_bitvector_at (← occLabel 4789) 128
    let elt ← undefined_bitvector_at (← occLabel 4790) 32
    let t0 := Sail.BitVec.extractLsb c 31 0 +++ Sail.BitVec.extractLsb b 127 32
    let low ← su1lowLoop a t0 (Sail.BitVec.extractLsb c 127 64) elt seed
    let high ← su1highLoop a t0 (Sail.BitVec.extractLsb low.2 63 0) low.1 low.2
    V_set d.val 128 high.2) s = _
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, checked]
  | ok _ u =>
    simp only [bind, EStateM.bind, checked, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      su1lowLoop_run, su1highLoop_run, schedule1Value, schedule1, schedule1Sites,
      BtiStep.bumpsState, List.range', List.foldl_cons, List.foldl_nil]
    rw [lowWords, pack_words]

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

theorem step_sha256h {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash =
      Form.value Form.sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA256)
            (VectorResult.prog hashSites ⟨rd.toNat, rd.isLt⟩
              (hashValue true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (hashModel_run true ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨9, by change 9 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash
      (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 16 5) _ = _
    have h12 : fld word 12 1 = 0#1 :=
      (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
    rw [hrd, hrn, h12, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, HaveSHA256Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

theorem step_sha256h2 {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash =
      Form.value Form.sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA256)
            (VectorResult.prog hashSites ⟨rd.toNat, rd.isLt⟩
              (hashValue false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (hashModel_run false ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨10, by change 10 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash
      (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 16 5) _ = _
    have h12 : fld word 12 1 = 1#1 :=
      (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
    rw [hrd, hrn, h12, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, HaveSHA256Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha256su0 {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 =
      Form.value Form.sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA256)
            (VectorResult.prog schedule0Sites ⟨rd.toNat, rd.isLt⟩
              (schedule0Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (schedule0Model_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨11, by change 11 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0
      (fld word 0 5) (fld word 5 5) _ = _
    rw [hrd, hrn]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, HaveSHA256Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha256su1 {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 =
      Form.value Form.sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA256)
            (VectorResult.prog schedule1Sites ⟨rd.toNat, rd.isLt⟩
              (schedule1Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (schedule1Model_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨12, by change 12 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, HaveSHA256Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoSha256
