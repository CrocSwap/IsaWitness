/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps
public import IsaWitness.Release.Export.Walk.VectorLoad

/-! Vector LDR with a register as offset: facts for the step. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

def loadReg := SimdFpRegister.Ldr.program

theorem loadReg_eq (x : SimdFpRegister.Ldr.Fields) :
    loadReg x = SimdFpRegister.registerProg true x.rn x.rm x.rt x.optionBits x.scaleBit
      (SimdFpUnsigned.transferSize x.high x.size) := rfl
end IsaWitness.Release.Export.TwoRunSimdSteps

namespace IsaWitness.Release.Export.Walk.Simd
open IsaWitness.Forms.Impl.Forms IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Export.TwoRunSimdSteps
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem ldrRegShape (f : SimdFpRegister.Ldr.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz)
    (valid : SimdFpRegister.optionInvalid f.optionBits = false) :
    ∀ c ∈ SimdFpRegister.Ldr.data.cases,
      IsaWitness.Release.Export.SvebM1b.BtiShape SimdFpRegister.Ldr.form.seeIndex []
        (registerVectorProg sz true f.rn f.rm f.rt.toFin (AddSubExtend.kind f.optionBits) (f.scaleBit == 1#1))
        (c.prog Rat f) := by
  have program : SimdFpRegister.Ldr.exec.prog f =
      registerVectorProg sz true f.rn f.rm f.rt.toFin (AddSubExtend.kind f.optionBits) (f.scaleBit == 1#1) := by
    change loadReg f = _
    rw [loadReg_eq, size]
    simp only [SimdFpRegister.registerProg, valid, Bool.false_eq_true, ↓reduceIte]
    rfl
  rw [← program]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨true, rfl⟩
  cases hc

end IsaWitness.Release.Export.Walk.Simd
end
