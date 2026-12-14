/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-! # `FormsStep` for `Crypto` SHA1 (6 forms: SHA1C/H/M/P/SU0/SU1; D1005) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoSha1

abbrev WordFn := BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32
abbrev HashState := BitVec 128 × BitVec 32

def hashRound (f : WordFn) (w : BitVec 128) (e : Nat) (acc : HashState) :
    BitVec 32 × HashState :=
  let x := acc.1
  let y := acc.2
  let t := f (Sail.BitVec.extractLsb x 63 32) (Sail.BitVec.extractLsb x 95 64)
    (Sail.BitVec.extractLsb x 127 96)
  let a := rotateLeft (Sail.BitVec.extractLsb x 31 0) 5
  let y := y + a + t + element w e 32
  let b := rotateLeft (Sail.BitVec.extractLsb x 63 32) 30
  let x := Sail.BitVec.updateSubrange x 63 32 b
  let mix := rotateLeft (y +++ x) 32
  (t, Sail.BitVec.extractLsb mix 127 0, Sail.BitVec.extractLsb mix 159 128)

def hashRounds (f : WordFn) (x : BitVec 128) (y : BitVec 32) (w : BitVec 128) : BitVec 128 :=
  ((List.range' 0 4).foldl (fun acc e => (hashRound f w e acc).2) (x, y)).1

private theorem hashLoop_value (f : WordFn) (w : BitVec 128) (xs : List Nat) (t : BitVec 32)
    (acc : HashState) :
    ((xs.foldl (fun (a : BitVec 32 × HashState) e => hashRound f w e a.2) (t, acc)).2) =
      xs.foldl (fun a e => (hashRound f w e a).2) acc := by
  induction xs generalizing t acc with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    obtain ⟨t', acc'⟩ := hashRound f w e acc
    exact ih t' acc'

def schedule0 (d n m : BitVec 128) : BitVec 128 :=
  ((Sail.BitVec.extractLsb n 63 0) +++ (Sail.BitVec.extractLsb d 127 64)) ^^^ d ^^^ m

def schedule1 (d n : BitVec 128) : BitVec 128 :=
  let t := d ^^^ (n >>> 32)
  let w0 := rotateLeft (Sail.BitVec.extractLsb t 31 0) 1
  let w1 := rotateLeft (Sail.BitVec.extractLsb t 63 32) 1
  let w2 := rotateLeft (Sail.BitVec.extractLsb t 95 64) 1
  let w3 := rotateLeft (Sail.BitVec.extractLsb t 127 96) 1
  let w4 := rotateLeft (Sail.BitVec.extractLsb t 31 0) 2
  ((w3 ^^^ w4) +++ w2) +++ w1 +++ w0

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

private theorem replaceWords (seed : BitVec 128) (w0 w1 w2 w3 : BitVec 32) :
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

private def modelRound (f : WordFn) (w : BitVec 128) (e : Int)
    (acc : BitVec 32 × HashState) : SailM (ForInStep (BitVec 32 × HashState)) := do
  let (_, x, y) := acc
  let t : BitVec 32 :=
    f (Sail.BitVec.extractLsb x 63 32) (Sail.BitVec.extractLsb x 95 64)
      (Sail.BitVec.extractLsb x 127 96)
  let w__0 ← ((do (ROL (Sail.BitVec.extractLsb x 31 0) 5)) : SailM (BitVec 32))
  let w__1 ← ((do (Elem_read w e 32)) : SailM (BitVec 32))
  let y := ((((y + w__0) + t) + w__1) : BitVec 32)
  let w__2 ← ((do (ROL (Sail.BitVec.extractLsb x 63 32) 30)) : SailM (BitVec 32))
  let x := ((Sail.BitVec.updateSubrange x 63 32 w__2) : BitVec 128)
  let split_vec ← ((do (ROL (y +++ x) 32)) : SailM (BitVec (32 + 128)))
  let y : BitVec 32 := Sail.BitVec.extractLsb split_vec 159 128
  let x : BitVec 128 := Sail.BitVec.extractLsb split_vec 127 0
  pure (ForInStep.yield (t, x, y))

private theorem modelRound_run (f : WordFn) (w : BitVec 128) (i : Nat) (hi : i < 4)
    (acc : BitVec 32 × HashState) (s : State) :
    modelRound f w i acc s = .ok (.yield (hashRound f w i acc.2)) s := by
  obtain ⟨t, x, y⟩ := acc
  have bound : (i + 1) * 32 ≤ 128 := by omega
  have h5 (b : BitVec 32) : ROL b 5 s = .ok (rotateLeft b 5) s :=
    rotateLeft_run b 5 (by decide) s
  have h30 (b : BitVec 32) : ROL b 30 s = .ok (rotateLeft b 30) s :=
    rotateLeft_run b 30 (by decide) s
  have h32 (b : BitVec 160) : ROL b 32 s = .ok (rotateLeft b 32) s :=
    rotateLeft_run b 32 (by decide) s
  simp [modelRound, hashRound, bind, EStateM.bind, pure, EStateM.pure,
    element_run w i 32 bound, h5, h30, h32]

private def modelHashLoop (f : WordFn) (w x : BitVec 128) (y t : BitVec 32) :
    SailM (BitVec 32 × HashState) :=
  ((do
    let loop_e_lower : Nat := 0
    let loop_e_upper : Nat := 3
    (do
      let mut loop_vars := (t, x, y)
      for e in [loop_e_lower:loop_e_upper:1]i do
        let (t, x, y) := loop_vars
        loop_vars ← do
          let t : BitVec 32 :=
            f (Sail.BitVec.extractLsb x 63 32) (Sail.BitVec.extractLsb x 95 64)
              (Sail.BitVec.extractLsb x 127 96)
          let w__0 ← ((do (ROL (Sail.BitVec.extractLsb x 31 0) 5)) : SailM (BitVec 32))
          let w__1 ← ((do (Elem_read w e 32)) : SailM (BitVec 32))
          let y := ((((y + w__0) + t) + w__1) : BitVec 32)
          let w__2 ← ((do (ROL (Sail.BitVec.extractLsb x 63 32) 30)) : SailM (BitVec 32))
          let x := ((Sail.BitVec.updateSubrange x 63 32 w__2) : BitVec 128)
          let split_vec ← ((do (ROL (y +++ x) 32)) : SailM (BitVec (32 + 128)))
          let y : BitVec 32 := Sail.BitVec.extractLsb split_vec 159 128
          let x : BitVec 128 := Sail.BitVec.extractLsb split_vec 127 0
          (pure ((t, x, y)))
      (pure loop_vars))) : SailM ((BitVec 32) × (BitVec 128) × (BitVec 32)))

private theorem hashLoop_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (f : WordFn) (w x : BitVec 128) (y t : BitVec 32) (s : State) :
    modelHashLoop f w x y t s = .ok
      ((List.range' 0 4).foldl
        (fun (acc : BitVec 32 × HashState) e => hashRound f w e acc.2) (t, x, y)) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) (t, x, y) (modelRound f w))
    (fun a => pure a) s = _
  simp only [EStateM.bind,
    rangeFold_run 4 _ _ _ _ (fun i hi acc => modelRound_run f w i hi acc s),
    pure, EStateM.pure]

def sha1HashValue (f : WordFn) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  hashRounds f (readV d 128 r) (readV n 32 r) (readV m 128 r)

def sha1hValue (n : Fin 32) (r : Regs) : BitVec 32 :=
  rotateLeft (readV n 32 r) 30

def sha1su0Value (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  schedule0 (readV d 128 r) (readV n 128 r) (readV m 128 r)

def sha1su1Value (d n : Fin 32) (r : Regs) : BitVec 128 :=
  schedule1 (readV d 128 r) (readV n 128 r)

private def schedule1Val (d n seed : BitVec 128) : SailM (BitVec 128) := do
  let t := d ^^^ (n >>> 32)
  let w0 ← ROL (Sail.BitVec.extractLsb t 31 0) 1
  let w1 ← ROL (Sail.BitVec.extractLsb t 63 32) 1
  let w2 ← ROL (Sail.BitVec.extractLsb t 95 64) 1
  let w3 ← ROL (Sail.BitVec.extractLsb t 127 96) 1
  let w4 ← ROL (Sail.BitVec.extractLsb t 31 0) 2
  pure (Sail.BitVec.updateSubrange
    (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange
      (Sail.BitVec.updateSubrange seed 31 0 w0) 63 32 w1) 95 64 w2) 127 96 (w3 ^^^ w4))

private theorem schedule1Val_run (d n seed : BitVec 128) (s : State) :
    schedule1Val d n seed s = .ok (schedule1 d n) s := by
  have r1 (v : BitVec 32) : ROL v 1 s = .ok (rotateLeft v 1) s := rotateLeft_run v 1 (by decide) s
  have r2 (v : BitVec 32) : ROL v 2 s = .ok (rotateLeft v 2) s := rotateLeft_run v 2 (by decide) s
  simp only [schedule1Val, schedule1, bind, EStateM.bind, pure, EStateM.pure, r1, r2, replaceWords]

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

private theorem sha1c_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose d.val m.val n.val)
      [4782] d (sha1HashValue SHAchoose d n m) := by
  intro s
  have r32 (i : Fin 32) (t : State) := readV_run i 32 (by simp [Width]) t
  have r128 (i : Fin 32) (t : State) := readV_run i 128 (by simp [Width]) t
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let a ← V_read d.val 128
    let b ← V_read n.val 32
    let c ← V_read m.val 128
    let seed ← undefined_bitvector_at (← occLabel 4782) 32
    let out ← modelHashLoop SHAchoose c a b seed
    V_set d.val 128 out.2.1) s = _
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp [bind, EStateM.bind, hc]
  | ok _ t =>
    simp [bind, EStateM.bind, hc, r32, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      sha1HashValue, BtiStep.bumpsState, hashLoop_run]
    unfold hashRounds; rw [hashLoop_value]

private theorem sha1h_run (d n : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha2op_sha1_hash d.val n.val)
      [] d (sha1hValue n) := by
  intro s
  have r32 (i : Fin 32) (t : State) := readV_run i 32 (by simp [Width]) t
  have rot (v : BitVec 32) (t : State) : ROL v 30 t = .ok (rotateLeft v 30) t :=
    rotateLeft_run v 30 (by decide) t
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp [execute_aarch64_instrs_vector_crypto_sha2op_sha1_hash, bind, EStateM.bind, hc]
  | ok _ t =>
    simp [execute_aarch64_instrs_vector_crypto_sha2op_sha1_hash, bind, EStateM.bind, hc,
      r32, rot, sha1hValue, BtiStep.bumpsState]

private theorem sha1m_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority d.val m.val n.val)
      [4783] d (sha1HashValue SHAmajority d n m) := by
  intro s
  have r32 (i : Fin 32) (t : State) := readV_run i 32 (by simp [Width]) t
  have r128 (i : Fin 32) (t : State) := readV_run i 128 (by simp [Width]) t
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let a ← V_read d.val 128
    let b ← V_read n.val 32
    let c ← V_read m.val 128
    let seed ← undefined_bitvector_at (← occLabel 4783) 32
    let out ← modelHashLoop SHAmajority c a b seed
    V_set d.val 128 out.2.1) s = _
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp [bind, EStateM.bind, hc]
  | ok _ t =>
    simp [bind, EStateM.bind, hc, r32, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      sha1HashValue, BtiStep.bumpsState, hashLoop_run]
    unfold hashRounds; rw [hashLoop_value]

private theorem sha1p_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity d.val m.val n.val)
      [4784] d (sha1HashValue SHAparity d n m) := by
  intro s
  have r32 (i : Fin 32) (t : State) := readV_run i 32 (by simp [Width]) t
  have r128 (i : Fin 32) (t : State) := readV_run i 128 (by simp [Width]) t
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let a ← V_read d.val 128
    let b ← V_read n.val 32
    let c ← V_read m.val 128
    let seed ← undefined_bitvector_at (← occLabel 4784) 32
    let out ← modelHashLoop SHAparity c a b seed
    V_set d.val 128 out.2.1) s = _
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp [bind, EStateM.bind, hc]
  | ok _ t =>
    simp [bind, EStateM.bind, hc, r32, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      sha1HashValue, BtiStep.bumpsState, hashLoop_run]
    unfold hashRounds; rw [hashLoop_value]

private theorem sha1su0_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 d.val m.val n.val)
      [] d (sha1su0Value d n m) := by
  intro s
  have r128 (i : Fin 32) (t : State) := readV_run i 128 (by simp [Width]) t
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    simp [execute_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, bind, EStateM.bind, hc]
  | ok _ t =>
    simp [execute_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, bind, EStateM.bind, hc,
      r128, sha1su0Value, schedule0, BtiStep.bumpsState]

private theorem sha1su1_run (d n : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 d.val n.val)
      [4785] d (sha1su1Value d n) := by
  intro s
  have r128 (i : Fin 32) (t : State) := readV_run i 128 (by simp [Width]) t
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let a ← V_read d.val 128
    let b ← V_read n.val 128
    let seed ← undefined_bitvector_at (← occLabel 4785) 128
    let out ← schedule1Val a b seed
    V_set d.val 128 out) s = _
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t => simp [bind, EStateM.bind, hc]
  | ok _ t =>
    simp [bind, EStateM.bind, hc, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      sha1su1Value, BtiStep.bumpsState, schedule1Val_run]

theorem step_sha1c {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose =
      Form.value Form.sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA1)
            (VectorResult.prog [4782] ⟨rd.toNat, rd.isLt⟩
              (sha1HashValue SHAchoose ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
                ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (sha1c_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨3, by change 3 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, HaveSHA1Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha1h {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash =
      Form.value Form.sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA1)
            (VectorResult.prog [] ⟨rd.toNat, rd.isLt⟩ (sha1hValue ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (sha1h_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨4, by change 4 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash
      (fld word 0 5) (fld word 5 5) _ = _
    rw [hrd, hrn]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, HaveSHA1Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha1m {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority =
      Form.value Form.sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA1)
            (VectorResult.prog [4783] ⟨rd.toNat, rd.isLt⟩
              (sha1HashValue SHAmajority ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
                ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (sha1m_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨5, by change 5 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, HaveSHA1Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha1p {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity =
      Form.value Form.sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA1)
            (VectorResult.prog [4784] ⟨rd.toNat, rd.isLt⟩
              (sha1HashValue SHAparity ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
                ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (sha1p_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨6, by change 6 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, HaveSHA1Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha1su0 {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 =
      Form.value Form.sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA1)
            (VectorResult.prog [] ⟨rd.toNat, rd.isLt⟩
              (sha1su0Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (sha1su0_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨7, by change 7 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, HaveSHA1Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha1su1 {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 =
      Form.value Form.sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA1)
            (VectorResult.prog [4785] ⟨rd.toNat, rd.isLt⟩
              (sha1su1Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (sha1su1_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨8, by change 8 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1
      (fld word 0 5) (fld word 5 5) _ = _
    rw [hrd, hrn]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, HaveSHA1Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoSha1
