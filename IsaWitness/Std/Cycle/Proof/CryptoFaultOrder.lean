/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
public import IsaWitness.Std.Cycle.Proof.FaultOrderFields
public import IsaWitness.Std.Forms.Crypto.Bundle
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Kit.FeatureProgram
import all IsaWitness.Std.Kit.VectorResult
import all IsaWitness.Std.Forms.Crypto.AesProgram

/-! # CryptoFaultOrder: the 32 crypto forms are `StaticFaultForm`

AES, SHA1/256/512, SHA3, SM3, SM4 and PMULL: feature gate, access guards, then a single vector write. -/

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

namespace FaultOrder

theorem featureWrap {F : Type} (f : Feature) (E : BtiStep.ExecSpec F) (h : ∀ a, FaultOrder (E.prog a)) (a : F) :
    FaultOrder ((FeatureProgram.wrap f E).prog a) :=
  closed.test (h a) fail

theorem aes (op : Forms.Crypto.AesOperation) (d n : Fin 32) : FaultOrder (Forms.Crypto.aesProgram op d n) :=
  adv (closed.bumps _ (writeV _ _))

end FaultOrder

local macro "crypto_fault" : tactic => `(tactic|
  (refine ⟨by decide +kernel, FaultOrder.cases _ _ _ (fun a => ?_)⟩
   first
    | exact FaultOrder.featureWrap _ _ (fun _ => FaultOrder.vector _ _ _) a
    | exact FaultOrder.featureWrap _ _ (fun _ => FaultOrder.aes _ _ _) a
    | exact FaultOrder.guarded (FaultOrder.vector _ _ _)
        (FaultOrder.guarded (FaultOrder.featureWrap _ _ (fun _ => FaultOrder.vector _ _ _) a) FaultOrder.fail)))

private theorem faultCrypto0 : StaticFaultForm IsaWitness.Std.Forms.Crypto.AESD.witness := by
  crypto_fault

private theorem faultCrypto1 : StaticFaultForm IsaWitness.Std.Forms.Crypto.AESE.witness := by
  crypto_fault

private theorem faultCrypto2 : StaticFaultForm IsaWitness.Std.Forms.Crypto.AESIMC.witness := by
  crypto_fault

private theorem faultCrypto3 : StaticFaultForm IsaWitness.Std.Forms.Crypto.AESMC.witness := by
  crypto_fault

private theorem faultCrypto4 : StaticFaultForm IsaWitness.Std.Forms.Crypto.BCAX.witness := by
  crypto_fault

private theorem faultCrypto5 : StaticFaultForm IsaWitness.Std.Forms.Crypto.EOR3.witness := by
  crypto_fault

private theorem faultCrypto6 : StaticFaultForm IsaWitness.Std.Forms.Crypto.PMULL.witness := by
  crypto_fault

private theorem faultCrypto7 : StaticFaultForm IsaWitness.Std.Forms.Crypto.RAX1.witness := by
  crypto_fault

private theorem faultCrypto8 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA1C.witness := by
  crypto_fault

private theorem faultCrypto9 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA1H.witness := by
  crypto_fault

private theorem faultCrypto10 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA1M.witness := by
  crypto_fault

private theorem faultCrypto11 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA1P.witness := by
  crypto_fault

private theorem faultCrypto12 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA1SU0.witness := by
  crypto_fault

private theorem faultCrypto13 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA1SU1.witness := by
  crypto_fault

private theorem faultCrypto14 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA256H2.witness := by
  crypto_fault

private theorem faultCrypto15 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA256H.witness := by
  crypto_fault

private theorem faultCrypto16 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA256SU0.witness := by
  crypto_fault

private theorem faultCrypto17 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA256SU1.witness := by
  crypto_fault

private theorem faultCrypto18 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA512H2.witness := by
  crypto_fault

private theorem faultCrypto19 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA512H.witness := by
  crypto_fault

private theorem faultCrypto20 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA512SU0.witness := by
  crypto_fault

private theorem faultCrypto21 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SHA512SU1.witness := by
  crypto_fault

private theorem faultCrypto22 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM3PARTW1.witness := by
  crypto_fault

private theorem faultCrypto23 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM3PARTW2.witness := by
  crypto_fault

private theorem faultCrypto24 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM3SS1.witness := by
  crypto_fault

private theorem faultCrypto25 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM3TT1A.witness := by
  crypto_fault

private theorem faultCrypto26 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM3TT1B.witness := by
  crypto_fault

private theorem faultCrypto27 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM3TT2A.witness := by
  crypto_fault

private theorem faultCrypto28 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM3TT2B.witness := by
  crypto_fault

private theorem faultCrypto29 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM4E.witness := by
  crypto_fault

private theorem faultCrypto30 : StaticFaultForm IsaWitness.Std.Forms.Crypto.SM4EKEY.witness := by
  crypto_fault

private theorem faultCrypto31 : StaticFaultForm IsaWitness.Std.Forms.Crypto.XAR.witness := by
  crypto_fault

@[expose] noncomputable def formsCryptoFaults : List Form :=
  [IsaWitness.Std.Forms.Crypto.AESD.form,
   IsaWitness.Std.Forms.Crypto.AESE.form,
   IsaWitness.Std.Forms.Crypto.AESIMC.form,
   IsaWitness.Std.Forms.Crypto.AESMC.form,
   IsaWitness.Std.Forms.Crypto.BCAX.form,
   IsaWitness.Std.Forms.Crypto.EOR3.form,
   IsaWitness.Std.Forms.Crypto.PMULL.form,
   IsaWitness.Std.Forms.Crypto.RAX1.form,
   IsaWitness.Std.Forms.Crypto.SHA1C.form,
   IsaWitness.Std.Forms.Crypto.SHA1H.form,
   IsaWitness.Std.Forms.Crypto.SHA1M.form,
   IsaWitness.Std.Forms.Crypto.SHA1P.form,
   IsaWitness.Std.Forms.Crypto.SHA1SU0.form,
   IsaWitness.Std.Forms.Crypto.SHA1SU1.form,
   IsaWitness.Std.Forms.Crypto.SHA256H2.form,
   IsaWitness.Std.Forms.Crypto.SHA256H.form,
   IsaWitness.Std.Forms.Crypto.SHA256SU0.form,
   IsaWitness.Std.Forms.Crypto.SHA256SU1.form,
   IsaWitness.Std.Forms.Crypto.SHA512H2.form,
   IsaWitness.Std.Forms.Crypto.SHA512H.form,
   IsaWitness.Std.Forms.Crypto.SHA512SU0.form,
   IsaWitness.Std.Forms.Crypto.SHA512SU1.form,
   IsaWitness.Std.Forms.Crypto.SM3PARTW1.form,
   IsaWitness.Std.Forms.Crypto.SM3PARTW2.form,
   IsaWitness.Std.Forms.Crypto.SM3SS1.form,
   IsaWitness.Std.Forms.Crypto.SM3TT1A.form,
   IsaWitness.Std.Forms.Crypto.SM3TT1B.form,
   IsaWitness.Std.Forms.Crypto.SM3TT2A.form,
   IsaWitness.Std.Forms.Crypto.SM3TT2B.form,
   IsaWitness.Std.Forms.Crypto.SM4E.form,
   IsaWitness.Std.Forms.Crypto.SM4EKEY.form,
   IsaWitness.Std.Forms.Crypto.XAR.form]

theorem checkedCryptoFaults : CheckedFaults formsCryptoFaults := by
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.AESD.witness rfl faultCrypto0 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.AESE.witness rfl faultCrypto1 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.AESIMC.witness rfl faultCrypto2 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.AESMC.witness rfl faultCrypto3 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.BCAX.witness rfl faultCrypto4 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.EOR3.witness rfl faultCrypto5 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.PMULL.witness rfl faultCrypto6 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.RAX1.witness rfl faultCrypto7 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA1C.witness rfl faultCrypto8 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA1H.witness rfl faultCrypto9 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA1M.witness rfl faultCrypto10 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA1P.witness rfl faultCrypto11 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA1SU0.witness rfl faultCrypto12 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA1SU1.witness rfl faultCrypto13 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA256H2.witness rfl faultCrypto14 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA256H.witness rfl faultCrypto15 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA256SU0.witness rfl faultCrypto16 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA256SU1.witness rfl faultCrypto17 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA512H2.witness rfl faultCrypto18 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA512H.witness rfl faultCrypto19 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA512SU0.witness rfl faultCrypto20 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SHA512SU1.witness rfl faultCrypto21 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM3PARTW1.witness rfl faultCrypto22 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM3PARTW2.witness rfl faultCrypto23 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM3SS1.witness rfl faultCrypto24 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM3TT1A.witness rfl faultCrypto25 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM3TT1B.witness rfl faultCrypto26 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM3TT2A.witness rfl faultCrypto27 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM3TT2B.witness rfl faultCrypto28 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM4E.witness rfl faultCrypto29 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.SM4EKEY.witness rfl faultCrypto30 ?_
  refine CheckedFaults.cons IsaWitness.Std.Forms.Crypto.XAR.witness rfl faultCrypto31 ?_
  exact CheckedFaults.nil

end
end IsaWitness.Std.Cycle.Proof
