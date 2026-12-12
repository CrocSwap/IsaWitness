/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.SaturatingExitKit
public import IsaWitness.Std.Cycle.Proof.CryptoFaultOrder
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.VectorResult
import all IsaWitness.Std.Forms.Crypto.AesProgram

/-! # CheckedCrypto: the 32 crypto forms are `AccessExit`

The body after the access guards is a vector write (`FpStop` vacuously); errors come from the feature gate,
access guards, decode prefix and BTI check. -/

open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

namespace AccessExit
variable {W : Footprint} {x : State}

theorem vectorResult {n : Nat} (sites : List Nat) (dst : Fin 32) (value : Regs → BitVec n) :
    AccessExit W x (VectorResult.prog sites dst value) := by
  unfold VectorResult.prog
  exact checkAdvSimd (of_fpStop (FpStop.control.bumps _ (FpStop.writeV _ _)))

theorem aes (op : Forms.Crypto.AesOperation) (d n : Fin 32) : AccessExit W x (Forms.Crypto.aesProgram op d n) := by
  unfold Forms.Crypto.aesProgram
  exact checkAdvSimd (of_fpStop (FpStop.control.bumps _ (FpStop.writeV _ _)))

end AccessExit

local macro "crypto_access" : tactic => `(tactic|
  (intro W x hs hd
   refine AccessExit.btiCases _ _ _ hd hs (fun a => ?_)
   first
    | exact AccessExit.featureWrap _ _ (fun _ => AccessExit.vectorResult _ _ _) a
    | exact AccessExit.featureWrap _ _ (fun _ => AccessExit.aes _ _ _) a
    | exact AccessExit.ite (AccessExit.vectorResult _ _ _)
        (AccessExit.ite (AccessExit.featureWrap _ _ (fun _ => AccessExit.vectorResult _ _ _) a) AccessExit.undefined)))

private theorem accessCrypto0 : AccessForm IsaWitness.Std.Forms.Crypto.AESD.witness := by
  crypto_access

private theorem accessCrypto1 : AccessForm IsaWitness.Std.Forms.Crypto.AESE.witness := by
  crypto_access

private theorem accessCrypto2 : AccessForm IsaWitness.Std.Forms.Crypto.AESIMC.witness := by
  crypto_access

private theorem accessCrypto3 : AccessForm IsaWitness.Std.Forms.Crypto.AESMC.witness := by
  crypto_access

private theorem accessCrypto4 : AccessForm IsaWitness.Std.Forms.Crypto.BCAX.witness := by
  crypto_access

private theorem accessCrypto5 : AccessForm IsaWitness.Std.Forms.Crypto.EOR3.witness := by
  crypto_access

private theorem accessCrypto6 : AccessForm IsaWitness.Std.Forms.Crypto.PMULL.witness := by
  crypto_access

private theorem accessCrypto7 : AccessForm IsaWitness.Std.Forms.Crypto.RAX1.witness := by
  crypto_access

private theorem accessCrypto8 : AccessForm IsaWitness.Std.Forms.Crypto.SHA1C.witness := by
  crypto_access

private theorem accessCrypto9 : AccessForm IsaWitness.Std.Forms.Crypto.SHA1H.witness := by
  crypto_access

private theorem accessCrypto10 : AccessForm IsaWitness.Std.Forms.Crypto.SHA1M.witness := by
  crypto_access

private theorem accessCrypto11 : AccessForm IsaWitness.Std.Forms.Crypto.SHA1P.witness := by
  crypto_access

private theorem accessCrypto12 : AccessForm IsaWitness.Std.Forms.Crypto.SHA1SU0.witness := by
  crypto_access

private theorem accessCrypto13 : AccessForm IsaWitness.Std.Forms.Crypto.SHA1SU1.witness := by
  crypto_access

private theorem accessCrypto14 : AccessForm IsaWitness.Std.Forms.Crypto.SHA256H2.witness := by
  crypto_access

private theorem accessCrypto15 : AccessForm IsaWitness.Std.Forms.Crypto.SHA256H.witness := by
  crypto_access

private theorem accessCrypto16 : AccessForm IsaWitness.Std.Forms.Crypto.SHA256SU0.witness := by
  crypto_access

private theorem accessCrypto17 : AccessForm IsaWitness.Std.Forms.Crypto.SHA256SU1.witness := by
  crypto_access

private theorem accessCrypto18 : AccessForm IsaWitness.Std.Forms.Crypto.SHA512H2.witness := by
  crypto_access

private theorem accessCrypto19 : AccessForm IsaWitness.Std.Forms.Crypto.SHA512H.witness := by
  crypto_access

private theorem accessCrypto20 : AccessForm IsaWitness.Std.Forms.Crypto.SHA512SU0.witness := by
  crypto_access

private theorem accessCrypto21 : AccessForm IsaWitness.Std.Forms.Crypto.SHA512SU1.witness := by
  crypto_access

private theorem accessCrypto22 : AccessForm IsaWitness.Std.Forms.Crypto.SM3PARTW1.witness := by
  crypto_access

private theorem accessCrypto23 : AccessForm IsaWitness.Std.Forms.Crypto.SM3PARTW2.witness := by
  crypto_access

private theorem accessCrypto24 : AccessForm IsaWitness.Std.Forms.Crypto.SM3SS1.witness := by
  crypto_access

private theorem accessCrypto25 : AccessForm IsaWitness.Std.Forms.Crypto.SM3TT1A.witness := by
  crypto_access

private theorem accessCrypto26 : AccessForm IsaWitness.Std.Forms.Crypto.SM3TT1B.witness := by
  crypto_access

private theorem accessCrypto27 : AccessForm IsaWitness.Std.Forms.Crypto.SM3TT2A.witness := by
  crypto_access

private theorem accessCrypto28 : AccessForm IsaWitness.Std.Forms.Crypto.SM3TT2B.witness := by
  crypto_access

private theorem accessCrypto29 : AccessForm IsaWitness.Std.Forms.Crypto.SM4E.witness := by
  crypto_access

private theorem accessCrypto30 : AccessForm IsaWitness.Std.Forms.Crypto.SM4EKEY.witness := by
  crypto_access

private theorem accessCrypto31 : AccessForm IsaWitness.Std.Forms.Crypto.XAR.witness := by
  crypto_access

@[expose] noncomputable def formsCrypto : List Form :=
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

theorem checkedCrypto : CheckedAccess formsCrypto := by
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.AESD.witness) rfl accessCrypto0 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.AESE.witness) rfl accessCrypto1 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.AESIMC.witness) rfl accessCrypto2 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.AESMC.witness) rfl accessCrypto3 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.BCAX.witness) rfl accessCrypto4 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.EOR3.witness) rfl accessCrypto5 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.PMULL.witness) rfl accessCrypto6 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.RAX1.witness) rfl accessCrypto7 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA1C.witness) rfl accessCrypto8 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA1H.witness) rfl accessCrypto9 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA1M.witness) rfl accessCrypto10 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA1P.witness) rfl accessCrypto11 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA1SU0.witness) rfl accessCrypto12 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA1SU1.witness) rfl accessCrypto13 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA256H2.witness) rfl accessCrypto14 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA256H.witness) rfl accessCrypto15 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA256SU0.witness) rfl accessCrypto16 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA256SU1.witness) rfl accessCrypto17 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA512H2.witness) rfl accessCrypto18 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA512H.witness) rfl accessCrypto19 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA512SU0.witness) rfl accessCrypto20 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SHA512SU1.witness) rfl accessCrypto21 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM3PARTW1.witness) rfl accessCrypto22 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM3PARTW2.witness) rfl accessCrypto23 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM3SS1.witness) rfl accessCrypto24 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM3TT1A.witness) rfl accessCrypto25 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM3TT1B.witness) rfl accessCrypto26 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM3TT2A.witness) rfl accessCrypto27 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM3TT2B.witness) rfl accessCrypto28 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM4E.witness) rfl accessCrypto29 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.SM4EKEY.witness) rfl accessCrypto30 ?_
  refine CheckedAccess.cons (w := IsaWitness.Std.Forms.Crypto.XAR.witness) rfl accessCrypto31 ?_
  exact CheckedAccess.nil

end
end IsaWitness.Std.Cycle.Proof
