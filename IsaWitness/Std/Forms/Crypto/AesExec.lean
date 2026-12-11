/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.Crypto.AesSubBytes
public import IsaWitness.Std.Forms.Crypto.AesMix
public import IsaWitness.Std.Kit.SimdReg

@[expose] public section

-- CORE: AES reads aliased vector registers, then runs the verified byte operation before the vector store.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.Forms.Crypto

inductive AesOperation where
  | round (decrypt : Bool)
  | mix (decrypt : Bool)

def aesSites : AesOperation → List Nat
  | .round false => [780]
  | .round true => [781]
  | .mix false => 3942 :: AESMixColumnsSites
  | .mix true => 3942 :: AESInvMixColumnsSites

def aesResult (op : AesOperation) (d n : Fin 32) (r : Regs) : BitVec 128 :=
  let src := SimdReg.readV n 128 r
  match op with
  | .round false => AESSubBytesValue (AESShiftRows (SimdReg.readV d 128 r ^^^ src))
  | .round true => AESInvSubBytesValue (AESInvShiftRows (SimdReg.readV d 128 r ^^^ src))
  | .mix false => AESMixColumnsValue src
  | .mix true => AESInvMixColumnsValue src

noncomputable def aesModel (op : AesOperation) (d n : Fin 32) : SailM Unit :=
  match op with
  | .round decrypt => execute_aarch64_instrs_vector_crypto_aes_round d.val decrypt n.val
  | .mix decrypt => execute_aarch64_instrs_vector_crypto_aes_mix d.val decrypt n.val

theorem aesModel_run (op : AesOperation) (d n : Fin 32) (s : State) :
    aesModel op d n s =
      match AArch64_CheckFPAdvSIMDEnabled () s with
      | .ok _ t =>
        V_set d.val 128 (aesResult op d n t.regs) (BtiStep.bumpsState (aesSites op) t)
      | .error e t => .error e t := by
  have hr (r : Fin 32) (t : State) := SimdReg.readV_run r 128 (by simp [SimdReg.Width]) t
  cases check : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    cases op <;>
      simp [aesModel, execute_aarch64_instrs_vector_crypto_aes_round, execute_aarch64_instrs_vector_crypto_aes_mix,
        bind, EStateM.bind, check]
  | ok unused t =>
    cases op with
    | round decrypt =>
      cases decrypt <;>
        simp [aesModel, execute_aarch64_instrs_vector_crypto_aes_round, bind, EStateM.bind, check, hr,
          AESSubBytesRun, AESInvSubBytesRun, aesSites, aesResult, BtiStep.bumpsState]
    | mix decrypt =>
      cases decrypt <;>
        simp [aesModel, execute_aarch64_instrs_vector_crypto_aes_mix, bind, EStateM.bind, check, hr,
          AESMixColumnsRun, AESInvMixColumnsRun, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
          get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, aesSites, aesResult, BtiStep.bumpsState]


end IsaWitness.Std.Forms.Crypto
