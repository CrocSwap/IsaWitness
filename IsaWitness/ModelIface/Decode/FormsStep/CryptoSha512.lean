/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-! # `FormsStep` for `Crypto` SHA512 (4 forms: SHA512H, SHA512H2, SHA512SU0, SHA512SU1; D1005) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.CryptoKit
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoSha512

private theorem getWrite {n w : Nat} (old : BitVec w) (value : BitVec n) (lo i : Nat)
    (hi : i < w) :
    (Sail.BitVec.updateSubrange' old lo n value).getLsbD i =
      if lo ≤ i ∧ i < lo + n then value.getLsbD (i - lo) else old.getLsbD i := by
  simp only [Sail.BitVec.updateSubrange', BitVec.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  by_cases below : i < lo
  · have h : ¬ lo ≤ i := by omega
    simp [below, h]
  by_cases inRange : i < lo + n
  · have lower : lo ≤ i := by omega
    have withinValue : i - lo < n := by omega
    have withinReg : i - lo < w := by omega
    simp [below, inRange, lower, withinValue, withinReg]
  · have h : ¬ i - lo < n := by omega
    have bitFalse : value.getLsbD (i - lo) = false := by
      rw [BitVec.getLsbD_eq_getMsbD]
      simp [h]
    simp [below, inRange, h, bitFalse]

private theorem lo_write (old : BitVec 128) (value : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange old 63 0 value) 63 0 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  have hr : i < 128 := by omega
  have hc : 0 ≤ i ∧ i < 0 + 64 := by omega
  change (BitVec.extractLsb' 0 64 (Sail.BitVec.updateSubrange' old 0 64 value)).getLsbD i = _
  simp only [BitVec.getLsbD_extractLsb', within, decide_true, Bool.true_and, Nat.zero_add,
    getWrite _ _ _ _ hr, hc, and_true, ite_true, Nat.sub_zero]

private theorem hi_write (old : BitVec 128) (value : BitVec 64) :
    Sail.BitVec.extractLsb (Sail.BitVec.updateSubrange old 127 64 value) 127 64 = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  have hr : 64 + i < 128 := by omega
  have hc : 64 ≤ 64 + i ∧ 64 + i < 64 + 64 := by omega
  change (BitVec.extractLsb' 64 64 (Sail.BitVec.updateSubrange' old 64 64 value)).getLsbD i = _
  simp only [BitVec.getLsbD_extractLsb', within, decide_true, Bool.true_and, getWrite _ _ _ _ hr,
    hc, and_true, ite_true, Nat.add_sub_cancel_left]

private theorem high_last (old : BitVec 128) (a b : BitVec 64) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange old 127 64 a) 127 64 b =
      Sail.BitVec.updateSubrange old 127 64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' old 64 64 a) 64 64 b).getLsbD i =
    (Sail.BitVec.updateSubrange' old 64 64 b).getLsbD i
  simp only [getWrite _ _ _ _ bound]
  split <;> simp_all

private theorem low_last (old : BitVec 128) (a b : BitVec 64) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange old 63 0 a) 63 0 b =
      Sail.BitVec.updateSubrange old 63 0 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' old 0 64 a) 0 64 b).getLsbD i =
    (Sail.BitVec.updateSubrange' old 0 64 b).getLsbD i
  simp only [getWrite _ _ _ _ bound]
  split <;> simp_all

private theorem low_high (old : BitVec 128) (a b : BitVec 64) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange old 63 0 a) 127 64 b = b +++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have appendLsb : (BitVec.append b a).getLsbD i =
      if i < 64 then a.getLsbD i else b.getLsbD (i - 64) := BitVec.getLsbD_append
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' old 0 64 a) 64 64 b).getLsbD i =
    (BitVec.append b a).getLsbD i
  simp only [getWrite _ _ _ _ bound, appendLsb]
  by_cases within : i < 64
  · simp only [ite_eq_left within, ite_eq_left (show 0 ≤ i ∧ i < 0 + 64 by omega),
      ite_eq_right (show ¬ (64 ≤ i ∧ i < 64 + 64) by omega), Nat.sub_zero]
  · simp only [ite_eq_right within, ite_eq_left (show 64 ≤ i ∧ i < 64 + 64 by omega)]

private theorem high_low (old : BitVec 128) (a b : BitVec 64) :
    Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange old 127 64 b) 63 0 a = b +++ a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have appendLsb : (BitVec.append b a).getLsbD i =
      if i < 64 then a.getLsbD i else b.getLsbD (i - 64) := BitVec.getLsbD_append
  change (Sail.BitVec.updateSubrange' (Sail.BitVec.updateSubrange' old 64 64 b) 0 64 a).getLsbD i =
    (BitVec.append b a).getLsbD i
  simp only [getWrite _ _ _ _ bound, appendLsb]
  by_cases within : i < 64
  · simp only [ite_eq_left within, ite_eq_left (show 0 ≤ i ∧ i < 0 + 64 by omega), Nat.sub_zero]
  · simp only [ite_eq_right within, ite_eq_right (show ¬ (0 ≤ i ∧ i < 0 + 64) by omega),
      ite_eq_left (show 64 ≤ i ∧ i < 64 + 64 by omega)]

def hMath (w x y : BitVec 128) : BitVec 128 :=
  let yHi := Sail.BitVec.extractLsb y 127 64
  let yLo := Sail.BitVec.extractLsb y 63 0
  let xHi := Sail.BitVec.extractLsb x 127 64
  let xLo := Sail.BitVec.extractLsb x 63 0
  let wHi := Sail.BitVec.extractLsb w 127 64
  let wLo := Sail.BitVec.extractLsb w 63 0
  let ms1 := (ROR yHi 14 ^^^ ROR yHi 18) ^^^ ROR yHi 41
  let high := (yHi &&& xLo) ^^^ (~~~yHi &&& xHi)
  let highResult := (high + ms1) + wHi
  let tmp := highResult + yLo
  let ms1' := (ROR tmp 14 ^^^ ROR tmp 18) ^^^ ROR tmp 41
  let low := (tmp &&& yHi) ^^^ (~~~tmp &&& xLo)
  let lowResult := (low + ms1') + wLo
  highResult +++ lowResult

def h2Math (w x y : BitVec 128) : BitVec 128 :=
  let yHi := Sail.BitVec.extractLsb y 127 64
  let yLo := Sail.BitVec.extractLsb y 63 0
  let xLo := Sail.BitVec.extractLsb x 63 0
  let wHi := Sail.BitVec.extractLsb w 127 64
  let wLo := Sail.BitVec.extractLsb w 63 0
  let ns0 := (ROR yLo 28 ^^^ ROR yLo 34) ^^^ ROR yLo 39
  let high := ((xLo &&& yHi) ^^^ (xLo &&& yLo)) ^^^ (yHi &&& yLo)
  let highResult := (high + ns0) + wHi
  let ns0' := (ROR highResult 28 ^^^ ROR highResult 34) ^^^ ROR highResult 39
  let low := ((highResult &&& yLo) ^^^ (highResult &&& yHi)) ^^^ (yHi &&& yLo)
  let lowResult := (low + ns0') + wLo
  highResult +++ lowResult

def su0Math (w x : BitVec 128) : BitVec 128 :=
  let wHi := Sail.BitVec.extractLsb w 127 64
  let wLo := Sail.BitVec.extractLsb w 63 0
  let xLo := Sail.BitVec.extractLsb x 63 0
  let s0 := (ROR wHi 1 ^^^ ROR wHi 8) ^^^ (0b0000000#7 +++ Sail.BitVec.extractLsb w 127 71)
  let low := wLo + s0
  let s0' := (ROR xLo 1 ^^^ ROR xLo 8) ^^^ (0b0000000#7 +++ Sail.BitVec.extractLsb x 63 7)
  let high := wHi + s0'
  high +++ low

def su1Math (w x y : BitVec 128) : BitVec 128 :=
  let xHi := Sail.BitVec.extractLsb x 127 64
  let xLo := Sail.BitVec.extractLsb x 63 0
  let wHi := Sail.BitVec.extractLsb w 127 64
  let wLo := Sail.BitVec.extractLsb w 63 0
  let yHi := Sail.BitVec.extractLsb y 127 64
  let yLo := Sail.BitVec.extractLsb y 63 0
  let s1 := (ROR xHi 19 ^^^ ROR xHi 61) ^^^ (0b000000#6 +++ Sail.BitVec.extractLsb x 127 70)
  let high := (wHi + s1) + yHi
  let s1' := (ROR xLo 19 ^^^ ROR xLo 61) ^^^ (0b000000#6 +++ Sail.BitVec.extractLsb x 63 6)
  let low := (wLo + s1') + yLo
  high +++ low

def hValue (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  hMath (readV d 128 r) (readV n 128 r) (readV m 128 r)

def h2Value (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  h2Math (readV d 128 r) (readV n 128 r) (readV m 128 r)

def su0Value (d n : Fin 32) (r : Regs) : BitVec 128 :=
  su0Math (readV d 128 r) (readV n 128 r)

def su1Value (d n m : Fin 32) (r : Regs) : BitVec 128 :=
  su1Math (readV d 128 r) (readV n 128 r) (readV m 128 r)

private theorem hModel_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha512_sha512h d.val m.val n.val)
      [4791] d (hValue d n m) := by
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha512_sha512h, bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [execute_aarch64_instrs_vector_crypto_sha512_sha512h, bind, EStateM.bind, hc, r128,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, regs, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil, hValue, hMath, Sail.BitVec.castWidth_eq,
      lo_write, hi_write, low_last, high_last]
    simp only [low_high, high_low]

private theorem h2Model_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha512_sha512h2 d.val m.val n.val)
      [4792] d (h2Value d n m) := by
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha512_sha512h2, bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [execute_aarch64_instrs_vector_crypto_sha512_sha512h2, bind, EStateM.bind, hc, r128,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, regs, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil, h2Value, h2Math, Sail.BitVec.castWidth_eq,
      lo_write, hi_write, low_last, high_last]
    simp only [low_high, high_low]

private theorem su0Model_run (d n : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha512_sha512su0 d.val n.val)
      [4793] d (su0Value d n) := by
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha512_sha512su0, bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [execute_aarch64_instrs_vector_crypto_sha512_sha512su0, bind, EStateM.bind, hc, r128,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, regs, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil, su0Value, su0Math, Sail.BitVec.castWidth_eq,
      lo_write, hi_write, low_last, high_last]
    simp only [low_high, high_low]

private theorem su1Model_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha512_sha512su1 d.val m.val n.val)
      [4794] d (su1Value d n m) := by
  intro s
  have r128 (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  have regs (site : Nat) (u : State) : (bumpState site u).regs = u.regs := rfl
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha512_sha512su1, bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [execute_aarch64_instrs_vector_crypto_sha512_sha512su1, bind, EStateM.bind, hc, r128,
      occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
      MonadStateOf.get, EStateM.get, pure, EStateM.pure, regs, BtiStep.bumpsState,
      List.foldl_cons, List.foldl_nil, su1Value, su1Math, Sail.BitVec.castWidth_eq,
      lo_write, hi_write, low_last, high_last]
    simp only [low_high, high_low]

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

theorem step_sha512h {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h =
      Form.value Form.sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA512)
            (VectorResult.prog [4791] ⟨rd.toNat, rd.isLt⟩
              (hValue ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (hModel_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨13, by change 13 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, HaveSHA512Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha512h2 {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2 =
      Form.value Form.sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA512)
            (VectorResult.prog [4792] ⟨rd.toNat, rd.isLt⟩
              (h2Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (h2Model_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨14, by change 14 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, HaveSHA512Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha512su0 {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0 =
      Form.value Form.sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA512)
            (VectorResult.prog [4793] ⟨rd.toNat, rd.isLt⟩
              (su0Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (su0Model_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨15, by change 15 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0
      (fld word 0 5) (fld word 5 5) _ = _
    rw [hrd, hrn]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, HaveSHA512Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_sha512su1 {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1 =
      Form.value Form.sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA512)
            (VectorResult.prog [4794] ⟨rd.toNat, rd.isLt⟩
              (su1Value ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (su1Model_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 10 < segs.length := by change 10 < 16; decide
    let arm := segs[10].get ⟨16, by change 16 < 43; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 10 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, HaveSHA512Ext,
      feature_run, featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoSha512
