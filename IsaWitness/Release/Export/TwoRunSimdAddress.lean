/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! Signed vector offsets and pair loads with writeback retain the decoder checks. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit
open ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- This names the pre-indexed vector LDR program. -/
def loadPre := SimdFpImmediate.LdrPre.program

/-- The pre-indexed vector LDR equation retains the signed immediate and size decoding. -/
theorem loadPre_eq (x : SimdFpImmediate.LdrPre.Fields) :
    loadPre x = SimdFpImmediate.immediateProg .preIndexed true x.rt x.rn x.imm
      (SimdFpUnsigned.transferSize x.high x.size) := rfl

/-- This names the pre-indexed vector STR program. -/
def storePre := SimdFpImmediate.StrPre.program

/-- The pre-indexed vector STR equation retains the signed immediate and size decoding. -/
theorem storePre_eq (x : SimdFpImmediate.StrPre.Fields) :
    storePre x = SimdFpImmediate.immediateProg .preIndexed false x.rt x.rn x.imm
      (SimdFpUnsigned.transferSize x.high x.size) := rfl

/-- This names the post-indexed vector LDP program. -/
def loadPairPost := SimdFpPair.LdpPost.program

/-- The post-indexed vector LDP equation retains BTI, size decoding and overlap handling. -/
theorem loadPairPost_eq (bti : Bool) (x : SimdFpPair.LdpPost.Fields) :
    loadPairPost bti x = SimdFpPair.pairDecodeProg .postIndexed x.rn x.rt x.rt2 x.imm x.opc bti := rfl

/-- This names the pre-indexed vector LDP program. -/
def loadPairPre := SimdFpPair.LdpPre.program

/-- The pre-indexed vector LDP equation retains BTI, size decoding and overlap handling. -/
theorem loadPairPre_eq (bti : Bool) (x : SimdFpPair.LdpPre.Fields) :
    loadPairPre bti x = SimdFpPair.pairDecodeProg .preIndexed x.rn x.rt x.rt2 x.imm x.opc bti := rfl

/-- This names the unscaled vector LDUR program. -/
def loadUnscaled := SimdFpImmediate.Ldur.program

/-- Vector LDUR uses the unscaled immediate program with the decoded size option. -/
theorem loadUnscaled_eq (x : SimdFpImmediate.Ldur.Fields) :
    loadUnscaled x = SimdFpImmediate.immediateProg .unscaled true x.rt x.rn x.imm
      (SimdFpUnsigned.transferSize x.high x.size) := rfl

/-- After size decoding, vector LDUR uses the sign-extended byte offset. -/
theorem loadUnscaled_size (x : SimdFpImmediate.Ldur.Fields) (sz : VectorTransferSize)
    (h : SimdFpUnsigned.transferSize x.high x.size = some sz) :
    loadUnscaled x = signedVectorProg .unscaled sz true x.rn x.rt.toFin (sign_extend x.imm 64) := by
  rw [loadUnscaled_eq, h]
  rfl

/-- LDUR Q uses the sign-extended nine-bit offset without writeback. -/
theorem loadUnscaledQ_eq (t n : BitVec 5) (imm : BitVec 9) :
    loadUnscaled ⟨0,1,imm,n,t⟩ =
      signedVectorProg .unscaled .quad true n t.toFin (imm.signExtend 64) := rfl

/-- LDUR D uses the sign-extended nine-bit offset without writeback. -/
theorem loadUnscaledD_eq (t n : BitVec 5) (imm : BitVec 9) :
    loadUnscaled ⟨3,0,imm,n,t⟩ =
      signedVectorProg .unscaled .double true n t.toFin (imm.signExtend 64) := rfl

/-- This names the unscaled vector STUR program. -/
def storeUnscaled := SimdFpImmediate.Stur.program

/-- Vector STUR uses the unscaled immediate program with the decoded size option. -/
theorem storeUnscaled_eq (x : SimdFpImmediate.Stur.Fields) :
    storeUnscaled x = SimdFpImmediate.immediateProg .unscaled false x.rt x.rn x.imm
      (SimdFpUnsigned.transferSize x.high x.size) := rfl

/-- After size decoding, vector STUR uses the sign-extended byte offset. -/
theorem storeUnscaled_size (x : SimdFpImmediate.Stur.Fields) (sz : VectorTransferSize)
    (h : SimdFpUnsigned.transferSize x.high x.size = some sz) :
    storeUnscaled x = signedVectorProg .unscaled sz false x.rn x.rt.toFin (sign_extend x.imm 64) := by
  rw [storeUnscaled_eq, h]
  rfl

/-- STUR Q uses the sign-extended nine-bit offset without writeback. -/
theorem storeUnscaledQ_eq (t n : BitVec 5) (imm : BitVec 9) :
    storeUnscaled ⟨0,1,imm,n,t⟩ =
      signedVectorProg .unscaled .quad false n t.toFin (imm.signExtend 64) := rfl

/-- STUR D uses the sign-extended nine-bit offset without writeback. -/
theorem storeUnscaledD_eq (t n : BitVec 5) (imm : BitVec 9) :
    storeUnscaled ⟨3,0,imm,n,t⟩ =
      signedVectorProg .unscaled .double false n t.toFin (imm.signExtend 64) := rfl

end IsaWitness.Release.Export.TwoRunSimdSteps
end
