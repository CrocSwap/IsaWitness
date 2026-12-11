/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.VectorResult
public import IsaWitness.Std.Forms.Crypto.Sha256Hash
public import IsaWitness.Std.Forms.Crypto.Sha256Schedule

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
set_option autoImplicit false

namespace IsaWitness.Std.Forms.Crypto.Sha256

def hashSites : List Nat := [4786, 790, 791, 792]

def hashValue (first : Bool) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  let a := readV d 128 r
  let b := readV n 128 r
  let w := readV m 128 r
  if first then hash a b w true else hash b a w false

theorem hashValue_reads (first : Bool) (d n m : Fin 32) :
    ReadsRegs VectorResult.reads (hashValue first d n m) := by
  intro r r' same
  have hd := agree_Z same d (VectorResult.reads_z d)
  have hn := agree_Z same n (VectorResult.reads_z n)
  have hm := agree_Z same m (VectorResult.reads_z m)
  simp [hashValue, readV, hd, hn, hm]

theorem hashModel_run (first : Bool) (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash d.val m.val n.val first)
      hashSites d (hashValue first d n m) := by
  intro s
  have read128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases checked : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash, bind, EStateM.bind, checked]
  | ok unused u =>
    cases first <;>
      simp [execute_aarch64_instrs_vector_crypto_sha3op_sha256_hash, bind, EStateM.bind, checked,
        occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
        EStateM.get, pure, EStateM.pure, read128, hash_run, hashValue, hashSites, BtiStep.bumpsState, regs]

def schedule0Value (d n : Fin 32) (r : Regs) : BitVec 128 :=
  schedule0 (readV d 128 r) (readV n 128 r)

def schedule1Value (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  schedule1 (readV d 128 r) (readV n 128 r) (readV m 128 r)

theorem schedule0Value_reads (d n : Fin 32) :
    ReadsRegs VectorResult.reads (schedule0Value d n) := by
  intro r r' same
  have hd := agree_Z same d (VectorResult.reads_z d)
  have hn := agree_Z same n (VectorResult.reads_z n)
  simp [schedule0Value, readV, hd, hn]

theorem schedule1Value_reads (d n m : Fin 32) :
    ReadsRegs VectorResult.reads (schedule1Value d n m) := by
  intro r r' same
  have hd := agree_Z same d (VectorResult.reads_z d)
  have hn := agree_Z same n (VectorResult.reads_z n)
  have hm := agree_Z same m (VectorResult.reads_z m)
  simp [schedule1Value, readV, hd, hn, hm]

def schedule0Sites : List Nat := [4787, 4788]
def schedule1Sites : List Nat := [4789, 4790]

theorem schedule0Model_run (d n : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 d.val n.val)
      schedule0Sites d (schedule0Value d n) := by
  intro s
  have read128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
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
  | ok unused u =>
    simp only [bind, EStateM.bind, checked, read128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, su0Loop_run,
      schedule0_fold, schedule0Value, schedule0Sites, BtiStep.bumpsState]
    rfl

theorem schedule1Model_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 d.val m.val n.val)
      schedule1Sites d (schedule1Value d n m) := by
  intro s
  have read128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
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
  | ok unused u =>
    simp only [bind, EStateM.bind, checked, read128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, su1lowLoop_run,
      su1highLoop_run, schedule1Value, schedule1Sites, BtiStep.bumpsState]
    let afterSeed := bumpState 4789 u
    let afterElt := bumpState 4790 afterSeed
    let seed := oracleChoiceSource.chooseAt (Primitive.bitvector 128) (nextLabel 4789 u) afterSeed.choiceState
    let elt := oracleChoiceSource.chooseAt (Primitive.bitvector 32) (nextLabel 4790 afterSeed) afterElt.choiceState
    exact congrArg (fun value => V_set d.val 128 value afterElt)
      (schedule1_fold (readV d 128 u.regs) (readV n 128 u.regs) (readV m 128 u.regs) seed elt)



end IsaWitness.Std.Forms.Crypto.Sha256
