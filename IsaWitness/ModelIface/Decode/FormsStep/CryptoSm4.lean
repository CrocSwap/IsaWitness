/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-! # `FormsStep` for `Crypto` SM4 (2 forms: SM4E, SM4EKEY; D1005) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoSm4

abbrev Acc := BitVec 32 × BitVec 32 × BitVec 128

def byteStep (v : BitVec 32) (i : Nat) : BitVec 32 := insert v i 8 (Sbox (element v i 8))

def substitute (v : BitVec 32) : BitVec 32 :=
  (List.range' 0 4).foldl byteStep v

private def modelByte (i : Int) (v : BitVec 32) : SailM (ForInStep (BitVec 32)) := do
  let x ← Elem_read v i 8
  let out ← Elem_set v i 8 (Sbox x)
  pure (.yield out)

private theorem modelByte_run (i : Nat) (bound : i < 4) (v : BitVec 32) (s : State) :
    modelByte i v s = .ok (.yield (byteStep v i)) s := by
  have h : (i + 1) * 8 ≤ 32 := by omega
  simp only [modelByte, byteStep, bind, EStateM.bind, pure, EStateM.pure,
    element_run v i 8 h, insert_run v i 8 _ h]

private def modelSubstitute (intval : BitVec 32) : SailM (BitVec 32) :=
  ((do
    let loop_i_lower : Nat := 0
    let loop_i_upper : Nat := 3
    (do
      let mut loop_vars_1 := intval
      for i in [loop_i_lower:loop_i_upper:1]i do
        let intval := loop_vars_1
        loop_vars_1 ← do
          let w__1 ← ((do (Elem_read intval i 8)) : SailM (BitVec 8))
          (Elem_set intval i 8 (Sbox w__1))
      (pure loop_vars_1))) : SailM (BitVec 32))

private theorem substitute_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (x : BitVec 32) (s : State) :
    modelSubstitute x s = .ok (substitute x) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) x modelByte) (fun v => pure v) s = _
  simp only [EStateM.bind, rangeFold_run 4 _ _ _ _ (fun i hi acc => modelByte_run i hi acc s),
    pure, EStateM.pure, substitute]

private theorem bind_ok {α β : Type} {compute : SailM α} {s : State} {x : α}
    (next : α → SailM β) (h : compute s = .ok x s) :
    EStateM.bind compute next s = next x s := by
  simp only [EStateM.bind, h]

def encRound (keys : BitVec 128) (lane : Nat) (roundresult : BitVec 128) : Acc :=
  let roundkey : BitVec 32 := element keys lane 32
  let intval : BitVec 32 :=
    ((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 127 96)) ^^^
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 95 64)))) ^^^
      (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 63 32)))) ^^^ roundkey)
  let intval := substitute intval
  let intval : BitVec 32 :=
    ((((intval ^^^ rotateLeft intval 2) ^^^ rotateLeft intval 10) ^^^
      rotateLeft intval 18) ^^^ rotateLeft intval 24)
  let intval : BitVec 32 :=
    intval ^^^ Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 31 0)
  let roundresult := Sail.BitVec.updateSubrange roundresult 31 0
    (Sail.BitVec.extractLsb roundresult 63 32)
  let roundresult := Sail.BitVec.updateSubrange roundresult 63 32
    (Sail.BitVec.extractLsb roundresult 95 64)
  let roundresult := Sail.BitVec.updateSubrange roundresult 95 64
    (Sail.BitVec.extractLsb roundresult 127 96)
  let roundresult := Sail.BitVec.updateSubrange roundresult 127 96 intval
  (intval, roundkey, roundresult)

private def encStep (Vn : BitVec 128) (index : Int) (a : Acc) : SailM (ForInStep Acc) := do
  let roundresult := a.2.2
  let w__0 ← ((do (Elem_read Vn index 32)) : SailM (BitVec 32))
  let roundkey := (w__0 : BitVec 32)
  let intval : BitVec 32 :=
    ((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 127 96)) ^^^
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 95 64)))) ^^^
      (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 63 32)))) ^^^ roundkey)
  let intval ← modelSubstitute intval
  let w__3 ← ((do (ROL intval 2)) : SailM (BitVec 32))
  let w__4 ← ((do (ROL intval 10)) : SailM (BitVec 32))
  let w__5 ← ((do (ROL intval 18)) : SailM (BitVec 32))
  let w__6 ← ((do (ROL intval 24)) : SailM (BitVec 32))
  let intval := (((((intval ^^^ w__3) ^^^ w__4) ^^^ w__5) ^^^ w__6) : BitVec 32)
  let intval : BitVec 32 :=
    intval ^^^ Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 31 0)
  let roundresult := Sail.BitVec.updateSubrange roundresult 31 0
    (Sail.BitVec.extractLsb roundresult 63 32)
  let roundresult := Sail.BitVec.updateSubrange roundresult 63 32
    (Sail.BitVec.extractLsb roundresult 95 64)
  let roundresult := Sail.BitVec.updateSubrange roundresult 95 64
    (Sail.BitVec.extractLsb roundresult 127 96)
  let roundresult := Sail.BitVec.updateSubrange roundresult 127 96 intval
  pure (.yield (intval, roundkey, roundresult))

private theorem encStep_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (keys : BitVec 128) (lane : Nat) (hl : lane < 4) (a : Acc) (s : State) :
    encStep keys lane a s = .ok (.yield (encRound keys lane a.2.2)) s := by
  have bound : (lane + 1) * 32 ≤ 128 := by omega
  have rotate (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold encStep
  apply Eq.trans (bind_ok _ (element_run keys lane 32 bound s))
  apply Eq.trans (bind_ok _ (substitute_run _ s))
  apply Eq.trans (bind_ok _ (rotate 2 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 10 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 18 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 24 (by decide) _))
  rfl

private def encLoop (Vn roundresult : BitVec 128) (intval roundkey : BitVec 32) : SailM Acc :=
  ((do
    let loop_index_lower : Nat := 0
    let loop_index_upper : Nat := 3
    (do
      let mut loop_vars := (intval, roundkey, roundresult)
      for index in [loop_index_lower:loop_index_upper:1]i do
        let (intval, roundkey, roundresult) := loop_vars
        loop_vars ← do
          let w__0 ← ((do (Elem_read Vn index 32)) : SailM (BitVec 32))
          let roundkey := (w__0 : BitVec 32)
          let intval : BitVec 32 :=
            ((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
              ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 127 96)) ^^^
                (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 95 64)))) ^^^
              (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 63 32)))) ^^^
              roundkey)
          let intval ← modelSubstitute intval
          let w__3 ← ((do (ROL intval 2)) : SailM (BitVec 32))
          let w__4 ← ((do (ROL intval 10)) : SailM (BitVec 32))
          let w__5 ← ((do (ROL intval 18)) : SailM (BitVec 32))
          let w__6 ← ((do (ROL intval 24)) : SailM (BitVec 32))
          let intval := (((((intval ^^^ w__3) ^^^ w__4) ^^^ w__5) ^^^ w__6) : BitVec 32)
          let intval : BitVec 32 :=
            intval ^^^ Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 31 0)
          let roundresult := Sail.BitVec.updateSubrange roundresult 31 0
            (Sail.BitVec.extractLsb roundresult 63 32)
          let roundresult := Sail.BitVec.updateSubrange roundresult 63 32
            (Sail.BitVec.extractLsb roundresult 95 64)
          let roundresult := Sail.BitVec.updateSubrange roundresult 95 64
            (Sail.BitVec.extractLsb roundresult 127 96)
          let roundresult := Sail.BitVec.updateSubrange roundresult 127 96 intval
          (pure ((intval, roundkey, roundresult)))
      (pure loop_vars))) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 128)))

private theorem encLoop_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (keys r : BitVec 128) (a b : BitVec 32) (s : State) :
    encLoop keys r a b s =
      .ok ((List.range' 0 4).foldl (fun (acc : Acc) lane => encRound keys lane acc.2.2)
        (a, b, r)) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) (a, b, r) (encStep keys)) (fun v => pure v) s = _
  simp only [EStateM.bind, rangeFold_run 4 _ _ _ _ (fun i hi acc => encStep_run keys i hi acc s),
    pure, EStateM.pure]

def encMath (keys r : BitVec 128) : BitVec 128 :=
  (List.range' 0 4).foldl (fun v lane => (encRound keys lane v).2.2) r

private theorem encFold (keys r : BitVec 128) (a b : BitVec 32) (lanes : List Nat) :
    (lanes.foldl (fun (acc : Acc) lane => encRound keys lane acc.2.2) (a, b, r)).2.2 =
      lanes.foldl (fun v lane => (encRound keys lane v).2.2) r := by
  induction lanes generalizing a b r with
  | nil => rfl
  | cons lane rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨a', b', r'⟩ := encRound keys lane r
    exact ih r' a' b'

def encValue (d n : Fin 32) (r : Regs) : BitVec 128 :=
  encMath (readV n 128 r) (readV d 128 r)

private def encModel (d n : Fin 32) : SailM Unit := do
  AArch64_CheckFPAdvSIMDEnabled ()
  let keys ← V_read n.val 128
  let intval ← undefined_bitvector_at (← occLabel 4816) 32
  let roundkey ← undefined_bitvector_at (← occLabel 4817) 32
  let src ← V_read d.val 128
  let out ← encLoop keys src intval roundkey
  V_set d.val 128 out.2.2

private theorem encModel_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (d n : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm4_sm4enc d.val n.val)
      [4816, 4817] d (encValue d n) := by
  change VectorResult.ResultEquation (encModel d n) [4816, 4817] d (encValue d n)
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  unfold encModel
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [bind, EStateM.bind, hc, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, regs,
      encLoop_run, encFold, encValue, encMath, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]

def enckeyRound (keys : BitVec 128) (lane : Nat) (roundresult : BitVec 128) : Acc :=
  let const : BitVec 32 := element keys lane 32
  let intval : BitVec 32 :=
    ((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 127 96)) ^^^
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 95 64)))) ^^^
      (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 63 32)))) ^^^ const)
  let intval := substitute intval
  let intval : BitVec 32 := (intval ^^^ rotateLeft intval 13) ^^^ rotateLeft intval 23
  let intval : BitVec 32 :=
    intval ^^^ Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 31 0)
  let roundresult := Sail.BitVec.updateSubrange roundresult 31 0
    (Sail.BitVec.extractLsb roundresult 63 32)
  let roundresult := Sail.BitVec.updateSubrange roundresult 63 32
    (Sail.BitVec.extractLsb roundresult 95 64)
  let roundresult := Sail.BitVec.updateSubrange roundresult 95 64
    (Sail.BitVec.extractLsb roundresult 127 96)
  let roundresult := Sail.BitVec.updateSubrange roundresult 127 96 intval
  (const, intval, roundresult)

private def enckeyStep (Vm : BitVec 128) (index : Int) (a : Acc) : SailM (ForInStep Acc) := do
  let roundresult := a.2.2
  let w__0 ← ((do (Elem_read Vm index 32)) : SailM (BitVec 32))
  let const := (w__0 : BitVec 32)
  let intval : BitVec 32 :=
    ((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
      ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 127 96)) ^^^
        (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 95 64)))) ^^^
      (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 63 32)))) ^^^ const)
  let intval ← modelSubstitute intval
  let w__3 ← ((do (ROL intval 13)) : SailM (BitVec 32))
  let w__4 ← ((do (ROL intval 23)) : SailM (BitVec 32))
  let intval := (((intval ^^^ w__3) ^^^ w__4) : BitVec 32)
  let intval : BitVec 32 :=
    intval ^^^ Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 31 0)
  let roundresult := Sail.BitVec.updateSubrange roundresult 31 0
    (Sail.BitVec.extractLsb roundresult 63 32)
  let roundresult := Sail.BitVec.updateSubrange roundresult 63 32
    (Sail.BitVec.extractLsb roundresult 95 64)
  let roundresult := Sail.BitVec.updateSubrange roundresult 95 64
    (Sail.BitVec.extractLsb roundresult 127 96)
  let roundresult := Sail.BitVec.updateSubrange roundresult 127 96 intval
  pure (.yield (const, intval, roundresult))

private theorem enckeyStep_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (keys : BitVec 128) (lane : Nat) (hl : lane < 4) (a : Acc) (s : State) :
    enckeyStep keys lane a s = .ok (.yield (enckeyRound keys lane a.2.2)) s := by
  have bound : (lane + 1) * 32 ≤ 128 := by omega
  have rotate (k : Nat) (hk : k ≤ 32) (x : BitVec 32) :
      ROL x (Int.ofNat k) s = .ok (rotateLeft x k) s := rotateLeft_run x k hk s
  unfold enckeyStep
  apply Eq.trans (bind_ok _ (element_run keys lane 32 bound s))
  apply Eq.trans (bind_ok _ (substitute_run _ s))
  apply Eq.trans (bind_ok _ (rotate 13 (by decide) _))
  apply Eq.trans (bind_ok _ (rotate 23 (by decide) _))
  rfl

private def enckeyLoop (Vm roundresult : BitVec 128) (const intval : BitVec 32) : SailM Acc :=
  ((do
    let loop_index_lower : Nat := 0
    let loop_index_upper : Nat := 3
    (do
      let mut loop_vars := (const, intval, roundresult)
      for index in [loop_index_lower:loop_index_upper:1]i do
        let (const, intval, roundresult) := loop_vars
        loop_vars ← do
          let w__0 ← ((do (Elem_read Vm index 32)) : SailM (BitVec 32))
          let const := (w__0 : BitVec 32)
          let intval : BitVec 32 :=
            ((Sail.BitVec.castWidth (m := 32) ((Sail.BitVec.castWidth (m := 32)
              ((Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 127 96)) ^^^
                (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 95 64)))) ^^^
              (Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 63 32)))) ^^^
              const)
          let intval ← modelSubstitute intval
          let w__3 ← ((do (ROL intval 13)) : SailM (BitVec 32))
          let w__4 ← ((do (ROL intval 23)) : SailM (BitVec 32))
          let intval := (((intval ^^^ w__3) ^^^ w__4) : BitVec 32)
          let intval : BitVec 32 :=
            intval ^^^ Sail.BitVec.castWidth (m := 32) (Sail.BitVec.extractLsb roundresult 31 0)
          let roundresult := Sail.BitVec.updateSubrange roundresult 31 0
            (Sail.BitVec.extractLsb roundresult 63 32)
          let roundresult := Sail.BitVec.updateSubrange roundresult 63 32
            (Sail.BitVec.extractLsb roundresult 95 64)
          let roundresult := Sail.BitVec.updateSubrange roundresult 95 64
            (Sail.BitVec.extractLsb roundresult 127 96)
          let roundresult := Sail.BitVec.updateSubrange roundresult 127 96 intval
          (pure ((const, intval, roundresult)))
      (pure loop_vars))) : SailM ((BitVec 32) × (BitVec 32) × (BitVec 128)))

private theorem enckeyLoop_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (keys r : BitVec 128) (a b : BitVec 32) (s : State) :
    enckeyLoop keys r a b s =
      .ok ((List.range' 0 4).foldl (fun (acc : Acc) lane => enckeyRound keys lane acc.2.2)
        (a, b, r)) s := by
  change EStateM.bind
    (forIn (m := SailM) (RangeFold.bounds 4) (a, b, r) (enckeyStep keys)) (fun v => pure v) s = _
  simp only [EStateM.bind,
    rangeFold_run 4 _ _ _ _ (fun i hi acc => enckeyStep_run keys i hi acc s),
    pure, EStateM.pure]

def enckeyMath (keys r : BitVec 128) : BitVec 128 :=
  (List.range' 0 4).foldl (fun v lane => (enckeyRound keys lane v).2.2) r

private theorem enckeyFold (keys r : BitVec 128) (a b : BitVec 32) (lanes : List Nat) :
    (lanes.foldl (fun (acc : Acc) lane => enckeyRound keys lane acc.2.2) (a, b, r)).2.2 =
      lanes.foldl (fun v lane => (enckeyRound keys lane v).2.2) r := by
  induction lanes generalizing a b r with
  | nil => rfl
  | cons lane rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨a', b', r'⟩ := enckeyRound keys lane r
    exact ih r' a' b'

def enckeyValue (n m : Fin 32) (r : Regs) : BitVec 128 :=
  enckeyMath (readV m 128 r) (readV n 128 r)

private def enckeyModel (d n m : Fin 32) : SailM Unit := do
  AArch64_CheckFPAdvSIMDEnabled ()
  let keys ← V_read m.val 128
  let intval ← undefined_bitvector_at (← occLabel 4818) 32
  let const ← undefined_bitvector_at (← occLabel 4819) 32
  let src ← V_read n.val 128
  let out ← enckeyLoop keys src const intval
  V_set d.val 128 out.2.2

private theorem enckeyModel_run [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sm4_sm4enckey d.val m.val n.val)
      [4818, 4819] d (enckeyValue n m) := by
  change VectorResult.ResultEquation (enckeyModel d n m) [4818, 4819] d (enckeyValue n m)
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  unfold enckeyModel
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u => simp only [bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [bind, EStateM.bind, hc, r128, occLabel_run, PreSail.undefined_bitvector_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, regs,
      enckeyLoop_run, enckeyFold, enckeyValue, enckeyMath, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil]

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]

theorem step_sm4e {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc =
      Form.value Form.sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM4)
            (VectorResult.prog [4816, 4817] ⟨rd.toNat, rd.isLt⟩
              (encValue ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (encModel_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨33, by change 33 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc
      (fld word 0 5) (fld word 5 5) _ = _
    rw [hrd, hrn]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, HaveSM4Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sm4ekey {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey =
      Form.value Form.sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SM4)
            (VectorResult.prog [4818, 4819] ⟨rd.toNat, rd.isLt⟩
              (enckeyValue ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (enckeyModel_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨34, by change 34 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, HaveSM4Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoSm4
