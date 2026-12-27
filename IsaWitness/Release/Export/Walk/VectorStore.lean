/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.VectorStoreSite

/-! Single vector stores share a tagged memory access and project the low
bytes of the source before any base update. -/
open IsaWitness.Release.Export.SvebM1b (run_peek)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorImmediateMode VectorPairAddressing
  signedVectorProg vectorImmediatePrefix storeVectorThen vectorPairExit registerShift registerVectorProg)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

def storeBody (sz : VectorTransferSize) (rn rt : BitVec 5)
    (addr : BitVec 64 → BitVec 64) (mode : VectorPairAddressing) (off : BitVec 64)
    (i j : Nat) : Prog :=
  vectorImmediatePrefix i j .MemOp_STORE rn true fun acc base =>
    storeVectorThen sz rt.toFin (addr base) acc (vectorPairExit mode rn (base + off))

open SimdFpImmediate in
theorem strPostShape (f : StrPost.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz) :
    ∀ c ∈ StrPost.data.cases, BtiShape StrPost.form.seeIndex []
      (signedVectorProg .postIndexed sz false f.rn f.rt.toFin (sign_extend f.imm 64))
      (c.prog Rat f) := by
  have hp : immediateProg .postIndexed false f.rt f.rn f.imm
      (SimdFpUnsigned.transferSize f.high f.size) =
      signedVectorProg .postIndexed sz false f.rn f.rt.toFin (sign_extend f.imm 64) := by
    unfold immediateProg
    rw [size]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

open SimdFpRegister in
theorem strRegShape (f : Str.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (valid : optionInvalid f.optionBits = false) :
    ∀ c ∈ Str.data.cases, BtiShape Str.form.seeIndex []
      (registerVectorProg sz false f.rn f.rm f.rt.toFin
        (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind f.optionBits) (f.scaleBit == 1#1))
      (c.prog Rat f) := by
  have hp : registerProg false f.rn f.rm f.rt f.optionBits f.scaleBit
      (SimdFpUnsigned.transferSize f.high f.size) =
      registerVectorProg sz false f.rn f.rm f.rt.toFin
        (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind f.optionBits) (f.scaleBit == 1#1) := by
    unfold registerProg
    rw [size, valid]
    rfl
  rw [← hp]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

end IsaWitness.Release.Export.Walk.Simd
end
