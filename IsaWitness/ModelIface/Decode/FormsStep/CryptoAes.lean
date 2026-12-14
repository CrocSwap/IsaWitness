/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.CryptoKit

/-! # `FormsStep` for `Crypto` AES (4 forms: AESD, AESE, AESIMC, AESMC; D1005) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.CryptoAes

def subByte (table : BitVec 2048) (op : BitVec 128) (i : Nat) : BitVec 8 :=
  table.slice ((op.slice (8 * i) 8).toNat * 8) 8

def AESSubBytesTable : BitVec 2048 :=
  0x16BB54B00F2D99416842E6BF0D89A18C#128 +++ 0xDF2855CEE9871E9B948ED9691198F8E1#128 +++
  0x9E1DC186B95735610EF6034866B53E70#128 +++ 0x8A8BBD4B1F74DDE8C6B4A61C2E2578BA#128 +++
  0x08AE7A65EAF4566CA94ED58D6D37C8E7#128 +++ 0x79E4959162ACD3C25C2406490A3A32E0#128 +++
  0xDB0B5EDE14B8EE4688902A22DC4F8160#128 +++ 0x73195D643D7EA7C41744975FEC130CCD#128 +++
  0xD2F3FF1021DAB6BCF5389D928F40A351#128 +++ 0xA89F3C507F02F94585334D43FBAAEFD0#128 +++
  0xCF584C4A39BECB6A5BB1FC20ED00D153#128 +++ 0x842FE329B3D63B52A05A6E1B1A2C8309#128 +++
  0x75B227EBE28012079A059618C323C704#128 +++ 0x1531D871F1E5A534CCF73F362693FDB7#128 +++
  0xC072A49CAFA2D4ADF04759FA7DC982CA#128 +++ 0x76ABD7FE2B670130C56F6BF27B777C63#128

def AESSubBytesValue (op : BitVec 128) : BitVec 128 :=
  foldBytes 16 (subByte AESSubBytesTable op) 0

private theorem AESSubBytesRun (op : BitVec 128) (s : State) :
    AESSubBytes op s = .ok (AESSubBytesValue op) (bumpState 780 s) := by
  have byteNonnegative (byte : BitVec 8) : 0 ≤ (byte.toNat : Int) * 8 := by omega
  let seed := oracleChoiceSource.chooseAt (.bitvector 128)
    (nextLabel 780 s) (bumpState 780 s).choiceState
  have overwritten := foldBytes_seed (width := 128) (count := 16) (by decide)
    (subByte AESSubBytesTable op) seed
  unfold AESSubBytes AESSubBytesValue
  rw [← overwritten]
  simp (config := { decide := true }) only [
    Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Int.toNat_mul,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceLE, Int.reduceLT, Int.reduceGT,
    Int.emod_one, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte,
    forIn, instForInOfForIn', forIn', IntRange.instForIn'IntInferInstanceMembershipOfMonad,
    IntRange.forIn', IntRange.forIn'.loop.eq_1, Membership.mem, IntRange.instMemIntRange,
    and_true, true_and, false_and, bind, EStateM.bind, pure, EStateM.pure, byteNonnegative,
    occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
    MonadStateOf.get, EStateM.get]
  rfl

def AESInvSubBytesTable : BitVec 2048 :=
  0x7D0C2155631469E126D677BA7E042B17#128 +++ 0x619953833CBBEBC8B0F52AAE4D3BE0A0#128 +++
  0xEF9CC9939F7AE52D0D4AB519A97F5160#128 +++ 0x5FEC8027591012B131C7078833A8DD1F#128 +++
  0xF45ACD78FEC0DB9A2079D2C64B3E56FC#128 +++ 0x1BBE18AA0E62B76F89C5291D711AF147#128 +++
  0x6EDF751CE837F9E28535ADE72274AC96#128 +++ 0x73E6B4F0CECFF297EADC674F4111913A#128 +++
  0x6B8A130103BDAFC1020F3FCA8F1E2CD0#128 +++ 0x0645B3B80558E4F70AD3BC8C00ABD890#128 +++
  0x849D8DA75746155EDAB9EDFD5048706C#128 +++ 0x92B6655DCC5CA4D41698688664F6F872#128 +++
  0x25D18B6D49A25B76B224D92866A12E08#128 +++ 0x4EC3FA420B954CEE3D23C2A632947B54#128 +++
  0xCBE9DEC444438E3487FF2F9B8239E37C#128 +++ 0xFBD7F3819EA340BF38A53630D56A0952#128

def AESInvSubBytesValue (op : BitVec 128) : BitVec 128 :=
  foldBytes 16 (subByte AESInvSubBytesTable op) 0

private theorem AESInvSubBytesRun (op : BitVec 128) (s : State) :
    AESInvSubBytes op s = .ok (AESInvSubBytesValue op) (bumpState 781 s) := by
  have byteNonnegative (byte : BitVec 8) : 0 ≤ (byte.toNat : Int) * 8 := by omega
  let seed := oracleChoiceSource.chooseAt (.bitvector 128)
    (nextLabel 781 s) (bumpState 781 s).choiceState
  have overwritten := foldBytes_seed (width := 128) (count := 16) (by decide)
    (subByte AESInvSubBytesTable op) seed
  unfold AESInvSubBytes AESInvSubBytesValue
  rw [← overwritten]
  simp (config := { decide := true }) only [
    Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg, Int.toNat_natCast, Int.toNat_mul,
    Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceLE, Int.reduceLT, Int.reduceGT,
    Int.emod_one, Bool.true_and, Bool.false_and, ↓reduceIte, ↓reduceDIte,
    forIn, instForInOfForIn', forIn', IntRange.instForIn'IntInferInstanceMembershipOfMonad,
    IntRange.forIn', IntRange.forIn'.loop.eq_1, Membership.mem, IntRange.instMemIntRange,
    and_true, true_and, false_and, bind, EStateM.bind, pure, EStateM.pure, byteNonnegative,
    occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
    MonadStateOf.get, EStateM.get]
  rfl

def AESMixColumnsSites : List Nat := [782, 783, 784, 785]

def aesCol (op : BitVec 128) (base : Nat) : BitVec 32 :=
  ((BitVec.slice op (base + 96) 8 +++ BitVec.slice op (base + 64) 8) +++
    BitVec.slice op (base + 32) 8) +++ BitVec.slice op base 8

def aesPackCols (out0 out1 out2 out3 : BitVec 32) : BitVec 128 :=
  (((((((((((((((((BitVec.slice out3 (Sail.Int.toNatChecked (3 *i 8)) 8 +++
    BitVec.slice out2 (Sail.Int.toNatChecked (3 *i 8)) 8) +++
    BitVec.slice out1 (Sail.Int.toNatChecked (3 *i 8)) 8) +++
    BitVec.slice out0 (Sail.Int.toNatChecked (3 *i 8)) 8) +++
    BitVec.slice out3 (Sail.Int.toNatChecked (2 *i 8)) 8) +++
    BitVec.slice out2 (Sail.Int.toNatChecked (2 *i 8)) 8) +++
    BitVec.slice out1 (Sail.Int.toNatChecked (2 *i 8)) 8) +++
    BitVec.slice out0 (Sail.Int.toNatChecked (2 *i 8)) 8) +++
    BitVec.slice out3 (Sail.Int.toNatChecked (1 *i 8)) 8) +++
    BitVec.slice out2 (Sail.Int.toNatChecked (1 *i 8)) 8) +++
    BitVec.slice out1 (Sail.Int.toNatChecked (1 *i 8)) 8) +++
    BitVec.slice out0 (Sail.Int.toNatChecked (1 *i 8)) 8) +++
    BitVec.slice out3 (Sail.Int.toNatChecked (0 *i 8)) 8) +++
    BitVec.slice out2 (Sail.Int.toNatChecked (0 *i 8)) 8) +++
    BitVec.slice out1 (Sail.Int.toNatChecked (0 *i 8)) 8) +++
    BitVec.slice out0 (Sail.Int.toNatChecked (0 *i 8)) 8)))

def AESMixColumnsFold (op : BitVec 128) (seed0 seed1 seed2 seed3 : BitVec 32) : BitVec 128 :=
  let in0 := aesCol op 0
  let in1 := aesCol op 8
  let in2 := aesCol op 16
  let in3 := aesCol op 24
  let mix (a b c d : BitVec 32) (seed : BitVec 32) :=
    foldBytes 4 (fun i =>
      (Sail.BitVec.castWidth (m := 8)
        ((FFmul02 (BitVec.slice a (i * 8) 8) ^^^ FFmul03 (BitVec.slice b (i * 8) 8)) ^^^
          Sail.BitVec.castWidth (m := 8) (BitVec.slice c (i * 8) 8))) ^^^
        Sail.BitVec.castWidth (m := 8) (BitVec.slice d (i * 8) 8)) seed
  aesPackCols (mix in0 in1 in2 in3 seed0) (mix in1 in2 in3 in0 seed1)
    (mix in2 in3 in0 in1 seed2) (mix in3 in0 in1 in2 seed3)

def AESMixColumnsValue (op : BitVec 128) : BitVec 128 := AESMixColumnsFold op 0 0 0 0

private theorem AESMixColumnsSeed (op : BitVec 128) (s0 s1 s2 s3 : BitVec 32) :
    AESMixColumnsFold op s0 s1 s2 s3 = AESMixColumnsValue op := by
  unfold AESMixColumnsValue AESMixColumnsFold
  simp only [foldBytes_seed (width := 32) (count := 4) (by decide)]

private theorem AESMixColumnsRun (op : BitVec 128) (s : State) :
    AESMixColumns op s =
      .ok (AESMixColumnsValue op) (BtiStep.bumpsState AESMixColumnsSites s) := by
  let st0 := s
  let s0 := oracleChoiceSource.chooseAt (.bitvector 32) (nextLabel 782 st0) st0.choiceState
  let st1 := bumpState 782 st0
  let s1 := oracleChoiceSource.chooseAt (.bitvector 32) (nextLabel 783 st1) st1.choiceState
  let st2 := bumpState 783 st1
  let s2 := oracleChoiceSource.chooseAt (.bitvector 32) (nextLabel 784 st2) st2.choiceState
  let st3 := bumpState 784 st2
  let s3 := oracleChoiceSource.chooseAt (.bitvector 32) (nextLabel 785 st3) st3.choiceState
  rw [← AESMixColumnsSeed op s0 s1 s2 s3]
  simp (config := { decide := true }) only [
    AESMixColumns, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg,
    Int.toNat_natCast, Int.toNat_mul, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
    Int.reduceLE, Int.reduceLT, Int.reduceGT, Int.emod_one, Bool.true_and, Bool.false_and,
    ↓reduceIte, ↓reduceDIte, forIn, instForInOfForIn', forIn',
    IntRange.instForIn'IntInferInstanceMembershipOfMonad, IntRange.forIn',
    IntRange.forIn'.loop.eq_1, Membership.mem, IntRange.instMemIntRange,
    and_true, true_and, false_and, bind, EStateM.bind, pure, EStateM.pure,
    occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
    MonadStateOf.get, EStateM.get, Sail.BitVec.castWidth_eq]
  rfl

def AESInvMixColumnsSites : List Nat := [786, 787, 788, 789]

def AESInvMixColumnsFold (op : BitVec 128) (seed0 seed1 seed2 seed3 : BitVec 32) : BitVec 128 :=
  let in0 := aesCol op 0
  let in1 := aesCol op 8
  let in2 := aesCol op 16
  let in3 := aesCol op 24
  let out0 := foldBytes 4 (fun i =>
    (((FFmul0E (BitVec.slice in0 (i * 8) 8) ^^^ FFmul0B (BitVec.slice in1 (i * 8) 8)) ^^^
      FFmul0D (BitVec.slice in2 (i * 8) 8)) ^^^ FFmul09 (BitVec.slice in3 (i * 8) 8))) seed0
  let out1 := foldBytes 4 (fun i =>
    (((FFmul09 (BitVec.slice in0 (i * 8) 8) ^^^ FFmul0E (BitVec.slice in1 (i * 8) 8)) ^^^
      FFmul0B (BitVec.slice in2 (i * 8) 8)) ^^^ FFmul0D (BitVec.slice in3 (i * 8) 8))) seed1
  let out2 := foldBytes 4 (fun i =>
    (((FFmul0D (BitVec.slice in0 (i * 8) 8) ^^^ FFmul09 (BitVec.slice in1 (i * 8) 8)) ^^^
      FFmul0E (BitVec.slice in2 (i * 8) 8)) ^^^ FFmul0B (BitVec.slice in3 (i * 8) 8))) seed2
  let out3 := foldBytes 4 (fun i =>
    (((FFmul0B (BitVec.slice in0 (i * 8) 8) ^^^ FFmul0D (BitVec.slice in1 (i * 8) 8)) ^^^
      FFmul09 (BitVec.slice in2 (i * 8) 8)) ^^^ FFmul0E (BitVec.slice in3 (i * 8) 8))) seed3
  aesPackCols out0 out1 out2 out3

def AESInvMixColumnsValue (op : BitVec 128) : BitVec 128 := AESInvMixColumnsFold op 0 0 0 0

private theorem AESInvMixColumnsSeed (op : BitVec 128) (s0 s1 s2 s3 : BitVec 32) :
    AESInvMixColumnsFold op s0 s1 s2 s3 = AESInvMixColumnsValue op := by
  unfold AESInvMixColumnsValue AESInvMixColumnsFold
  simp only [foldBytes_seed (width := 32) (count := 4) (by decide)]

private theorem AESInvMixColumnsRun (op : BitVec 128) (s : State) :
    AESInvMixColumns op s =
      .ok (AESInvMixColumnsValue op) (BtiStep.bumpsState AESInvMixColumnsSites s) := by
  let st0 := s
  let s0 := oracleChoiceSource.chooseAt (.bitvector 32) (nextLabel 786 st0) st0.choiceState
  let st1 := bumpState 786 st0
  let s1 := oracleChoiceSource.chooseAt (.bitvector 32) (nextLabel 787 st1) st1.choiceState
  let st2 := bumpState 787 st1
  let s2 := oracleChoiceSource.chooseAt (.bitvector 32) (nextLabel 788 st2) st2.choiceState
  let st3 := bumpState 788 st2
  let s3 := oracleChoiceSource.chooseAt (.bitvector 32) (nextLabel 789 st3) st3.choiceState
  rw [← AESInvMixColumnsSeed op s0 s1 s2 s3]
  simp (config := { decide := true }) only [
    AESInvMixColumns, Sail.Int.toNatChecked, Int.toNatChecked, Int.natCast_nonneg,
    Int.toNat_natCast, Int.toNat_mul, Int.reduceAdd, Int.reduceSub, Int.reduceMul,
    Int.reduceLE, Int.reduceLT, Int.reduceGT, Int.emod_one, Bool.true_and, Bool.false_and,
    ↓reduceIte, ↓reduceDIte, forIn, instForInOfForIn', forIn',
    IntRange.instForIn'IntInferInstanceMembershipOfMonad, IntRange.forIn',
    IntRange.forIn'.loop.eq_1, Membership.mem, IntRange.instMemIntRange,
    and_true, true_and, false_and, bind, EStateM.bind, pure, EStateM.pure,
    occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe,
    MonadStateOf.get, EStateM.get, Sail.BitVec.castWidth_eq]
  rfl

inductive AesOperation where
  | round (decrypt : Bool)
  | mix (decrypt : Bool)

def aesSites : AesOperation → List Nat
  | .round false => [780]
  | .round true => [781]
  | .mix false => 3942 :: AESMixColumnsSites
  | .mix true => 3942 :: AESInvMixColumnsSites

def aesResult (op : AesOperation) (d n : Fin 32) (r : Regs) : BitVec 128 :=
  let src := readV n 128 r
  match op with
  | .round false => AESSubBytesValue (AESShiftRows (readV d 128 r ^^^ src))
  | .round true => AESInvSubBytesValue (AESInvShiftRows (readV d 128 r ^^^ src))
  | .mix false => AESMixColumnsValue src
  | .mix true => AESInvMixColumnsValue src

def aesModel (op : AesOperation) (d n : Fin 32) : SailM Unit :=
  match op with
  | .round decrypt => execute_aarch64_instrs_vector_crypto_aes_round d.val decrypt n.val
  | .mix decrypt => execute_aarch64_instrs_vector_crypto_aes_mix d.val decrypt n.val

private theorem aes_run (op : AesOperation) (d n : Fin 32) :
    VectorResult.ResultEquation (aesModel op d n) (aesSites op) d (aesResult op d n) := by
  intro s
  have hr (r : Fin 32) (t : State) := readV_run r 128 (by simp [Width]) t
  cases check : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    cases op <;>
      simp [aesModel, execute_aarch64_instrs_vector_crypto_aes_round,
        execute_aarch64_instrs_vector_crypto_aes_mix, bind, EStateM.bind, check]
  | ok _ t =>
    cases op with
    | round decrypt =>
      cases decrypt <;>
        simp [aesModel, execute_aarch64_instrs_vector_crypto_aes_round, bind, EStateM.bind, check,
          hr, AESSubBytesRun, AESInvSubBytesRun, aesSites, aesResult, BtiStep.bumpsState]
    | mix decrypt =>
      cases decrypt <;>
        simp [aesModel, execute_aarch64_instrs_vector_crypto_aes_mix, bind, EStateM.bind, check,
          hr, AESMixColumnsRun, AESInvMixColumnsRun, occLabel_run, PreSail.undefined_bitvector_at,
          PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
          aesSites, aesResult, BtiStep.bumpsState]

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]

theorem step_aesd {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.aesd_advsimd_aarch64_instrs_vector_crypto_aes_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.aesd_advsimd_aarch64_instrs_vector_crypto_aes_round =
      Form.value Form.aesd_advsimd_aarch64_instrs_vector_crypto_aes_round)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.aesd_advsimd_aarch64_instrs_vector_crypto_aes_round) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_AES)
            (VectorResult.prog (aesSites (.round true))
              ⟨rd.toNat, rd.isLt⟩
              (aesResult (.round true) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (aes_run (.round true) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨15, by change 15 < 39; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 0 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_aesd_advsimd_aarch64_instrs_vector_crypto_aes_round
      (fld word 0 5) (fld word 5 5) (fld word 12 1) _ = _
    have h12 : fld word 12 1 = 1#1 :=
      (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
    rw [hrd, hrn, h12]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, HaveAESExt, feature_run,
      featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, nat, aesModel,
      BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_aese {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.aese_advsimd_aarch64_instrs_vector_crypto_aes_round s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.aese_advsimd_aarch64_instrs_vector_crypto_aes_round =
      Form.value Form.aese_advsimd_aarch64_instrs_vector_crypto_aes_round)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.aese_advsimd_aarch64_instrs_vector_crypto_aes_round) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_AES)
            (VectorResult.prog (aesSites (.round false))
              ⟨rd.toNat, rd.isLt⟩
              (aesResult (.round false) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (aes_run (.round false) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨16, by change 16 < 39; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 0 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_aese_advsimd_aarch64_instrs_vector_crypto_aes_round
      (fld word 0 5) (fld word 5 5) (fld word 12 1) _ = _
    have h12 : fld word 12 1 = 0#1 :=
      (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
    rw [hrd, hrn, h12]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_aese_advsimd_aarch64_instrs_vector_crypto_aes_round, HaveAESExt, feature_run,
      featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, nat, aesModel,
      BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_aesimc {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix =
      Form.value Form.aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_AES)
            (VectorResult.prog (aesSites (.mix true))
              ⟨rd.toNat, rd.isLt⟩
              (aesResult (.mix true) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (aes_run (.mix true) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨17, by change 17 < 39; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 0 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix
      (fld word 0 5) (fld word 5 5) (fld word 12 1) _ = _
    have h12 : fld word 12 1 = 1#1 :=
      (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
    rw [hrd, hrn, h12]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, HaveAESExt, feature_run,
      featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, nat, aesModel,
      BtiStep.bumpsState, List.foldl_nil]
    rfl

theorem step_aesmc {real : Type} [Sail.SailReal real]
    (rn rd : BitVec 5) (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask Form.aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix =
      Form.value Form.aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti
          (.test (fun st => featureAt st.regs .FEAT_AES)
            (VectorResult.prog (aesSites (.mix false))
              ⟨rd.toNat, rd.isLt⟩
              (aesResult (.mix false) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩))
            (.raise (fun _ => .Error_Undefined ())))))).run s := by
  refine featureVectorResultStep ready hbti (by simp [Width]) ?_ ?_
    (aes_run (.mix false) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  all_goals
    intro hf
    let segs := blocks (real := real) pc word
    have hseg : 0 < segs.length := by change 0 < 16; decide
    let arm := segs[0].get ⟨18, by change 18 < 39; decide⟩
    have hroute := simdDecodePlain (real := real) pc s 0 hseg arm pinned
      (by decide) (by decide) ready (by decide +kernel) rfl
    rw [hroute]
    change decode_aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix
      (fld word 0 5) (fld word 5 5) (fld word 12 1) _ = _
    have h12 : fld word 12 1 = 0#1 :=
      (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
    rw [hrd, hrn, h12]
    have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
    simp (config := { decide := true }) only [
      decode_aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, HaveAESExt, feature_run,
      featureAt_see, bind, EStateM.bind, hf, Bool.not_true, Bool.not_false,
      BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte, nat, aesModel,
      BtiStep.bumpsState, List.foldl_nil]
    rfl

end IsaWitness.ModelIface.Decode.FormsStep.CryptoAes
