/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoSm3Part

/-! # `FormsStep` for `Crypto` SM3 rounds (4 forms: TT1A, TT1B, TT2A, TT2B; D1005) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.CryptoKit
open IsaWitness.ModelIface.Decode.FormsStep.CryptoSm3Part
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoSm3Rounds

private theorem bind_ok {α β : Type} {compute : SailM α} {s : State} {x : α}
    (next : α → SailM β) (h : compute s = .ok x s) :
    EStateM.bind compute next s = next x s := by
  simp only [EStateM.bind, h]

def tt1aMath (i : Nat) (Vd Vn Vm : BitVec 128) : BitVec 128 :=
  let WjPrime := element Vm i 32
  let w__0 := rotateLeft (Sail.BitVec.extractLsb Vd 127 96) 12
  let SS2 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vn 127 96)) ^^^ w__0
  let TT1 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32)) ^^^
      (Sail.BitVec.castWidth (m := 32)
        ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) ^^^
          (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64))))
  let TT1 : BitVec 32 := Sail.BitVec.extractLsb
    ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32)
        (TT1 + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 31 0)))) + SS2)) +
      WjPrime) 31 0
  TT1 +++ Sail.BitVec.extractLsb Vd 127 96 +++
    rotateLeft (Sail.BitVec.extractLsb Vd 95 64) 9 +++ Sail.BitVec.extractLsb Vd 63 32

private def tt1aStore (d : Fin 32) (i : Nat) (Vd Vn Vm result : BitVec 128) : SailM Unit := do
  let WjPrime ← ((do (Elem_read Vm i 32)) : SailM (BitVec 32))
  let w__0 ← ((do (ROL (Sail.BitVec.extractLsb Vd 127 96) 12)) : SailM (BitVec 32))
  let SS2 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vn 127 96)) ^^^ w__0
  let TT1 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32)) ^^^
      (Sail.BitVec.castWidth (m := 32)
        ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) ^^^
          (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64))))
  let TT1 : BitVec 32 := Sail.BitVec.extractLsb
    ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32)
        (TT1 + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 31 0)))) + SS2)) +
      WjPrime) 31 0
  let result : BitVec 128 :=
    Sail.BitVec.updateSubrange result 31 0 (Sail.BitVec.extractLsb Vd 63 32)
  let w__1 ← ((do (ROL (Sail.BitVec.extractLsb Vd 95 64) 9)) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result 63 32 w__1) : BitVec 128)
  let result : BitVec 128 :=
    Sail.BitVec.updateSubrange result 95 64 (Sail.BitVec.extractLsb Vd 127 96)
  let result : BitVec 128 := Sail.BitVec.updateSubrange result 127 96 TT1
  V_set d.val 128 result

private theorem tt1aStore_run (d : Fin 32) (i : Nat) (hi : i < 4)
    (vd vn vm seed : BitVec 128) (s : State) :
    tt1aStore d i vd vn vm seed s = V_set d.val 128 (tt1aMath i vd vn vm) s := by
  have hi' : (i + 1) * 32 ≤ 128 := by omega
  have rot (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold tt1aStore
  apply Eq.trans (bind_ok _ (element_run vm i 32 hi' s))
  apply Eq.trans (bind_ok _ (rot 12 (by decide) _))
  apply Eq.trans (bind_ok _ (rot 9 (by decide) _))
  exact congrArg (fun v => V_set d.val 128 v s) (replaceWords seed _ _ _ _)

def tt1aValue (i : Nat) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  tt1aMath i (readV d 128 r) (readV n 128 r) (readV m 128 r)

private theorem tt1aModel_run (i : Nat) (hi : i < 4) (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm3_sm3tt1a d.val i m.val n.val)
      [4812] d (tt1aValue i d n m) := by
  intro s
  have r128 (j : Fin 32) (u : State) := readV_run j 128 (by simp [Width]) u
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let mVal ← V_read m.val 128
    let nVal ← V_read n.val 128
    let dVal ← V_read d.val 128
    let seed ← undefined_bitvector_at (← occLabel 4812) 128
    tt1aStore d i dVal nVal mVal seed) s = _
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [bind, EStateM.bind, hc, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      tt1aStore_run d i hi, tt1aValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

def tt1bMath (i : Nat) (Vd Vn Vm : BitVec 128) : BitVec 128 :=
  let WjPrime := element Vm i 32
  let w__0 := rotateLeft (Sail.BitVec.extractLsb Vd 127 96) 12
  let SS2 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vn 127 96)) ^^^ w__0
  let TT1 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) &&&
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32)))) |||
      (Sail.BitVec.castWidth (m := 32)
        ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) &&&
          (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64)))))) |||
    (Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32)) &&&
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64))))
  let TT1 : BitVec 32 := Sail.BitVec.extractLsb
    ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32)
        (TT1 + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 31 0)))) + SS2)) +
      WjPrime) 31 0
  TT1 +++ Sail.BitVec.extractLsb Vd 127 96 +++
    rotateLeft (Sail.BitVec.extractLsb Vd 95 64) 9 +++ Sail.BitVec.extractLsb Vd 63 32

private def tt1bStore (d : Fin 32) (i : Nat) (Vd Vn Vm result : BitVec 128) : SailM Unit := do
  let WjPrime ← ((do (Elem_read Vm i 32)) : SailM (BitVec 32))
  let w__0 ← ((do (ROL (Sail.BitVec.extractLsb Vd 127 96) 12)) : SailM (BitVec 32))
  let SS2 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vn 127 96)) ^^^ w__0
  let TT1 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) &&&
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32)))) |||
      (Sail.BitVec.castWidth (m := 32)
        ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) &&&
          (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64)))))) |||
    (Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32)) &&&
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64))))
  let TT1 : BitVec 32 := Sail.BitVec.extractLsb
    ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32)
        (TT1 + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 31 0)))) + SS2)) +
      WjPrime) 31 0
  let result : BitVec 128 :=
    Sail.BitVec.updateSubrange result 31 0 (Sail.BitVec.extractLsb Vd 63 32)
  let w__1 ← ((do (ROL (Sail.BitVec.extractLsb Vd 95 64) 9)) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result 63 32 w__1) : BitVec 128)
  let result : BitVec 128 :=
    Sail.BitVec.updateSubrange result 95 64 (Sail.BitVec.extractLsb Vd 127 96)
  let result : BitVec 128 := Sail.BitVec.updateSubrange result 127 96 TT1
  V_set d.val 128 result

private theorem tt1bStore_run (d : Fin 32) (i : Nat) (hi : i < 4)
    (vd vn vm seed : BitVec 128) (s : State) :
    tt1bStore d i vd vn vm seed s = V_set d.val 128 (tt1bMath i vd vn vm) s := by
  have hi' : (i + 1) * 32 ≤ 128 := by omega
  have rot (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold tt1bStore
  apply Eq.trans (bind_ok _ (element_run vm i 32 hi' s))
  apply Eq.trans (bind_ok _ (rot 12 (by decide) _))
  apply Eq.trans (bind_ok _ (rot 9 (by decide) _))
  exact congrArg (fun v => V_set d.val 128 v s) (replaceWords seed _ _ _ _)

def tt1bValue (i : Nat) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  tt1bMath i (readV d 128 r) (readV n 128 r) (readV m 128 r)

private theorem tt1bModel_run (i : Nat) (hi : i < 4) (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm3_sm3tt1b d.val i m.val n.val)
      [4813] d (tt1bValue i d n m) := by
  intro s
  have r128 (j : Fin 32) (u : State) := readV_run j 128 (by simp [Width]) u
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let mVal ← V_read m.val 128
    let nVal ← V_read n.val 128
    let dVal ← V_read d.val 128
    let seed ← undefined_bitvector_at (← occLabel 4813) 128
    tt1bStore d i dVal nVal mVal seed) s = _
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [bind, EStateM.bind, hc, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      tt1bStore_run d i hi, tt1bValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

def tt2aMath (i : Nat) (Vd Vn Vm : BitVec 128) : BitVec 128 :=
  let Wj := element Vm i 32
  let TT2 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32)) ^^^
      (Sail.BitVec.castWidth (m := 32)
        ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) ^^^
          (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64))))
  let TT2 : BitVec 32 := Sail.BitVec.extractLsb
    ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32)
        (TT2 + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 31 0)))) +
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vn 127 96)))) + Wj) 31 0
  ((TT2 ^^^ rotateLeft TT2 9) ^^^ rotateLeft TT2 17) +++ Sail.BitVec.extractLsb Vd 127 96 +++
    rotateLeft (Sail.BitVec.extractLsb Vd 95 64) 19 +++ Sail.BitVec.extractLsb Vd 63 32

private def tt2aStore (d : Fin 32) (i : Nat) (Vd Vn Vm result : BitVec 128) : SailM Unit := do
  let Wj ← ((do (Elem_read Vm i 32)) : SailM (BitVec 32))
  let TT2 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32)) ^^^
      (Sail.BitVec.castWidth (m := 32)
        ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) ^^^
          (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64))))
  let TT2 : BitVec 32 := Sail.BitVec.extractLsb
    ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32)
        (TT2 + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 31 0)))) +
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vn 127 96)))) + Wj) 31 0
  let result : BitVec 128 :=
    Sail.BitVec.updateSubrange result 31 0 (Sail.BitVec.extractLsb Vd 63 32)
  let w__0 ← ((do (ROL (Sail.BitVec.extractLsb Vd 95 64) 19)) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result 63 32 w__0) : BitVec 128)
  let result : BitVec 128 :=
    Sail.BitVec.updateSubrange result 95 64 (Sail.BitVec.extractLsb Vd 127 96)
  let w__1 ← ((do (ROL TT2 9)) : SailM (BitVec 32))
  let w__2 ← ((do (ROL TT2 17)) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result 127 96 ((TT2 ^^^ w__1) ^^^ w__2)) : BitVec 128)
  V_set d.val 128 result

private theorem tt2aStore_run (d : Fin 32) (i : Nat) (hi : i < 4)
    (vd vn vm seed : BitVec 128) (s : State) :
    tt2aStore d i vd vn vm seed s = V_set d.val 128 (tt2aMath i vd vn vm) s := by
  have hi' : (i + 1) * 32 ≤ 128 := by omega
  have rot (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold tt2aStore
  apply Eq.trans (bind_ok _ (element_run vm i 32 hi' s))
  apply Eq.trans (bind_ok _ (rot 19 (by decide) _))
  apply Eq.trans (bind_ok _ (rot 9 (by decide) _))
  apply Eq.trans (bind_ok _ (rot 17 (by decide) _))
  exact congrArg (fun v => V_set d.val 128 v s) (replaceWords seed _ _ _ _)

def tt2aValue (i : Nat) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  tt2aMath i (readV d 128 r) (readV n 128 r) (readV m 128 r)

private theorem tt2aModel_run (i : Nat) (hi : i < 4) (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm3_sm3tt2a d.val i m.val n.val)
      [4814] d (tt2aValue i d n m) := by
  intro s
  have r128 (j : Fin 32) (u : State) := readV_run j 128 (by simp [Width]) u
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let mVal ← V_read m.val 128
    let nVal ← V_read n.val 128
    let dVal ← V_read d.val 128
    let seed ← undefined_bitvector_at (← occLabel 4814) 128
    tt2aStore d i dVal nVal mVal seed) s = _
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [bind, EStateM.bind, hc, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      tt2aStore_run d i hi, tt2aValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

def tt2bMath (i : Nat) (Vd Vn Vm : BitVec 128) : BitVec 128 :=
  let Wj := element Vm i 32
  let TT2 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) &&&
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64)))) |||
    (Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Complement.complement (Sail.BitVec.extractLsb Vd 127 96)))
        &&& (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32))))
  let TT2 : BitVec 32 := Sail.BitVec.extractLsb
    ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32)
        (TT2 + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 31 0)))) +
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vn 127 96)))) + Wj) 31 0
  ((TT2 ^^^ rotateLeft TT2 9) ^^^ rotateLeft TT2 17) +++ Sail.BitVec.extractLsb Vd 127 96 +++
    rotateLeft (Sail.BitVec.extractLsb Vd 95 64) 19 +++ Sail.BitVec.extractLsb Vd 63 32

private def tt2bStore (d : Fin 32) (i : Nat) (Vd Vn Vm result : BitVec 128) : SailM Unit := do
  let Wj ← ((do (Elem_read Vm i 32)) : SailM (BitVec 32))
  let TT2 : BitVec 32 :=
    (Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 127 96)) &&&
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 95 64)))) |||
    (Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Complement.complement (Sail.BitVec.extractLsb Vd 127 96)))
        &&& (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 63 32))))
  let TT2 : BitVec 32 := Sail.BitVec.extractLsb
    ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32)
        (TT2 + (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vd 31 0)))) +
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb Vn 127 96)))) + Wj) 31 0
  let result : BitVec 128 :=
    Sail.BitVec.updateSubrange result 31 0 (Sail.BitVec.extractLsb Vd 63 32)
  let w__0 ← ((do (ROL (Sail.BitVec.extractLsb Vd 95 64) 19)) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result 63 32 w__0) : BitVec 128)
  let result : BitVec 128 :=
    Sail.BitVec.updateSubrange result 95 64 (Sail.BitVec.extractLsb Vd 127 96)
  let w__1 ← ((do (ROL TT2 9)) : SailM (BitVec 32))
  let w__2 ← ((do (ROL TT2 17)) : SailM (BitVec 32))
  let result := ((Sail.BitVec.updateSubrange result 127 96 ((TT2 ^^^ w__1) ^^^ w__2)) : BitVec 128)
  V_set d.val 128 result

private theorem tt2bStore_run (d : Fin 32) (i : Nat) (hi : i < 4)
    (vd vn vm seed : BitVec 128) (s : State) :
    tt2bStore d i vd vn vm seed s = V_set d.val 128 (tt2bMath i vd vn vm) s := by
  have hi' : (i + 1) * 32 ≤ 128 := by omega
  have rot (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold tt2bStore
  apply Eq.trans (bind_ok _ (element_run vm i 32 hi' s))
  apply Eq.trans (bind_ok _ (rot 19 (by decide) _))
  apply Eq.trans (bind_ok _ (rot 9 (by decide) _))
  apply Eq.trans (bind_ok _ (rot 17 (by decide) _))
  exact congrArg (fun v => V_set d.val 128 v s) (replaceWords seed _ _ _ _)

def tt2bValue (i : Nat) (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  tt2bMath i (readV d 128 r) (readV n 128 r) (readV m 128 r)

private theorem tt2bModel_run (i : Nat) (hi : i < 4) (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm3_sm3tt2b d.val i m.val n.val)
      [4815] d (tt2bValue i d n m) := by
  intro s
  have r128 (j : Fin 32) (u : State) := readV_run j 128 (by simp [Width]) u
  change (do
    AArch64_CheckFPAdvSIMDEnabled ()
    let mVal ← V_read m.val 128
    let nVal ← V_read n.val 128
    let dVal ← V_read d.val 128
    let seed ← undefined_bitvector_at (← occLabel 4815) 128
    tt2bStore d i dVal nVal mVal seed) s = _
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [bind, EStateM.bind, hc, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      tt2bStore_run d i hi, tt2bValue, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

theorem step_sm3tt1a {real : Type} [Sail.SailReal real]
    (rm : BitVec 5) (imm2 : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a =
      Form.value Form.sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a)
    (hrm : fld word 16 5 = rm) (himm : fld word 12 2 = imm2)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM3)
            (VectorResult.prog [4812] ⟨rd.toNat, rd.isLt⟩
              (tt1aValue imm2.toNat ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (tt1aModel_run imm2.toNat imm2.isLt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨29, by change 29 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a
      (fld word 0 5) (fld word 5 5) (fld word 12 2) (fld word 16 5) _ = _
    rw [hrd, hrn, himm, hrm]
    have nat5 (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    have nat2 (v : BitVec 2) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, HaveSM3Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat5, nat2, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sm3tt1b {real : Type} [Sail.SailReal real]
    (rm : BitVec 5) (imm2 : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b =
      Form.value Form.sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b)
    (hrm : fld word 16 5 = rm) (himm : fld word 12 2 = imm2)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM3)
            (VectorResult.prog [4813] ⟨rd.toNat, rd.isLt⟩
              (tt1bValue imm2.toNat ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (tt1bModel_run imm2.toNat imm2.isLt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨30, by change 30 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b
      (fld word 0 5) (fld word 5 5) (fld word 12 2) (fld word 16 5) _ = _
    rw [hrd, hrn, himm, hrm]
    have nat5 (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    have nat2 (v : BitVec 2) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, HaveSM3Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat5, nat2, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sm3tt2a {real : Type} [Sail.SailReal real]
    (rm : BitVec 5) (imm2 : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a =
      Form.value Form.sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a)
    (hrm : fld word 16 5 = rm) (himm : fld word 12 2 = imm2)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM3)
            (VectorResult.prog [4814] ⟨rd.toNat, rd.isLt⟩
              (tt2aValue imm2.toNat ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (tt2aModel_run imm2.toNat imm2.isLt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨31, by change 31 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a
      (fld word 0 5) (fld word 5 5) (fld word 12 2) (fld word 16 5) _ = _
    rw [hrd, hrn, himm, hrm]
    have nat5 (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    have nat2 (v : BitVec 2) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, HaveSM3Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat5, nat2, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sm3tt2b {real : Type} [Sail.SailReal real]
    (rm : BitVec 5) (imm2 : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b =
      Form.value Form.sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b)
    (hrm : fld word 16 5 = rm) (himm : fld word 12 2 = imm2)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM3)
            (VectorResult.prog [4815] ⟨rd.toNat, rd.isLt⟩
              (tt2bValue imm2.toNat ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (tt2bModel_run imm2.toNat imm2.isLt ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨32, by change 32 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b
      (fld word 0 5) (fld word 5 5) (fld word 12 2) (fld word 16 5) _ = _
    rw [hrd, hrn, himm, hrm]
    have nat5 (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    have nat2 (v : BitVec 2) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, HaveSM3Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat5, nat2, BtiStep.bumpsState, List.foldl_nil]
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoSm3Rounds
