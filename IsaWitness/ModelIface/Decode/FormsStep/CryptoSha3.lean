/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-! # `FormsStep` for `Crypto` SHA3 (4 forms: BCAX, EOR3, RAX1, XAR; D1005) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoSha3

def bcaxValue (rn rm ra : Fin 32) (r : Regs) : BitVec 128 :=
  readV rn 128 r ^^^ (readV rm 128 r &&& ~~~readV ra 128 r)

def eor3Value (rn rm ra : Fin 32) (r : Regs) : BitVec 128 :=
  (readV rn 128 r ^^^ readV rm 128 r) ^^^ readV ra 128 r

def rax1Halves (v : BitVec 128) : BitVec 128 :=
  rotateLeft (Sail.BitVec.extractLsb v 127 64) 1 +++
    rotateLeft (Sail.BitVec.extractLsb v 63 0) 1

def rax1Value (rn rm : Fin 32) (r : Regs) : BitVec 128 :=
  readV rn 128 r ^^^ rax1Halves (readV rm 128 r)

def xarValue (imm6 : BitVec 6) (rn rm : Fin 32) (r : Regs) : BitVec 128 :=
  let t := readV rn 128 r ^^^ readV rm 128 r
  ROR (Sail.BitVec.extractLsb t 127 64) imm6.toNat +++
    ROR (Sail.BitVec.extractLsb t 63 0) imm6.toNat

private theorem bcax_run (d n m a : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3_bcax a.val d.val m.val n.val)
      [] d (bcaxValue n m a) := by
  intro s
  have hR (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3_bcax, bind, EStateM.bind, hc]
  | ok _ u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3_bcax, bind, EStateM.bind, hc, hR,
      bcaxValue, BtiStep.bumpsState]

private theorem eor3_run (d n m a : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3_eor3 a.val d.val m.val n.val)
      [] d (eor3Value n m a) := by
  intro s
  have hR (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3_eor3, bind, EStateM.bind, hc]
  | ok _ u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3_eor3, bind, EStateM.bind, hc, hR,
      eor3Value, BtiStep.bumpsState]

private theorem rax1_run (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3_rax1 d.val m.val n.val)
      [] d (rax1Value n m) := by
  intro s
  have hR (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3_rax1, bind, EStateM.bind, hc]
  | ok _ u =>
    simp only [execute_aarch64_instrs_vector_crypto_sha3_rax1, bind, EStateM.bind, hc, hR,
      BtiStep.bumpsState, List.foldl_nil, rax1Value, rax1Halves]
    let hi := Sail.BitVec.extractLsb (readV m 128 u.regs) 127 64
    let lo := Sail.BitVec.extractLsb (readV m 128 u.regs) 63 0
    have hHi := rotateLeft_run hi 1 (by decide) u
    have hLo := rotateLeft_run lo 1 (by decide) u
    change (match ROL hi (1 : Nat) u with
      | .ok a t => match ROL lo (1 : Nat) t with
        | .ok b t' => V_set d.val 128 (readV n 128 u.regs ^^^ (a +++ b)) t'
        | .error e t' => .error e t'
      | .error e t => .error e t) = _
    rw [hHi]; dsimp only; rw [hLo]

private theorem xar_run (imm6 : BitVec 6) (d n m : Fin 32) :
    VectorResult.ResultEquation
      (execute_aarch64_instrs_vector_crypto_sha3_xar d.val imm6 m.val n.val)
      [] d (xarValue imm6 n m) := by
  intro s
  have hR (i : Fin 32) (u : State) := readV_run i 128 (by simp [Width]) u
  cases hc : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3_xar, bind, EStateM.bind, hc]
  | ok _ u =>
    simp [execute_aarch64_instrs_vector_crypto_sha3_xar, bind, EStateM.bind, hc, hR,
      xarValue, BtiStep.bumpsState]

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

theorem step_bcax {real : Type} [Sail.SailReal real]
    (rm ra rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax =
      Form.value Form.bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax)
    (hrm : fld word 16 5 = rm) (hra : fld word 10 5 = ra)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA3)
            (VectorResult.prog [] ⟨rd.toNat, rd.isLt⟩
              (bcaxValue ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (bcax_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨23, by change 23 < 39; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 0 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax
      (fld word 0 5) (fld word 5 5) (fld word 10 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hra, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, HaveSHA3Ext,
      feature_run, featureAt_see,
      bind, EStateM.bind, hf, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_eor3 {real : Type} [Sail.SailReal real]
    (rm ra rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3 =
      Form.value Form.eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3)
    (hrm : fld word 16 5 = rm) (hra : fld word 10 5 = ra)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA3)
            (VectorResult.prog [] ⟨rd.toNat, rd.isLt⟩
              (eor3Value ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (eor3_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨ra.toNat, ra.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 1 < segs.length := by change 1 < 16; decide
    let arm := segs[1].get ⟨28, by change 28 < 41; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 1 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3
      (fld word 0 5) (fld word 5 5) (fld word 10 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hra, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, HaveSHA3Ext,
      feature_run, featureAt_see,
      bind, EStateM.bind, hf, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_rax1 {real : Type} [Sail.SailReal real]
    (rm rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1 s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1 =
      Form.value Form.rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA3)
            (VectorResult.prog [] ⟨rd.toNat, rd.isLt⟩
              (rax1Value ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (rax1_run ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 8 < segs.length := by change 8 < 16; decide
    let arm := segs[8].get ⟨36, by change 36 < 42; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 8 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, HaveSHA3Ext,
      feature_run, featureAt_see,
      bind, EStateM.bind, hf, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_xar {real : Type} [Sail.SailReal real]
    (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar =
      Form.value Form.xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar)
    (hrm : fld word 16 5 = rm) (himm : fld word 10 6 = imm6)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_SHA3)
            (VectorResult.prog [] ⟨rd.toNat, rd.isLt⟩
              (xarValue imm6 ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (xar_run imm6 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨35, by change 35 < 36; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 14 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar
      (fld word 0 5) (fld word 5 5) (fld word 10 6) (fld word 16 5) _ = _
    rw [hrd, hrn, himm, hrm]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, HaveSHA3Ext,
      feature_run, featureAt_see,
      bind, EStateM.bind, hf, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      nat, BtiStep.bumpsState, List.foldl_nil]
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoSha3
