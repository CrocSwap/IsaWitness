/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunSimdSteps

/-! Vector STP with base writeback, before or after the memory transfer. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunSimdSteps
open Sail ArmFull
open IsaWitness.Std IsaWitness.Forms.Impl.Forms
open SimdFpPair IsaWitness.Forms.Impl.LdstKit
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

/-- The post-indexed vector STP program rejects a reserved size and otherwise uses the scaled pair offset. -/
theorem storePairPost_eq (x : StpPost.Fields) :
    StpPost.exec.prog x =
      match pairSize x.opc with
      | none => Prog.raise (fun _ => .Error_Undefined ())
      | some sz => strVectorPairProg .postIndexed sz x.rn x.rt.toFin x.rt2.toFin
          (pairOffset sz x.imm) := rfl

/-- With a decoded size, post-indexed STP stores the two vector registers in field order. -/
theorem stpPost_program (x : StpPost.Fields) (sz : VectorPairSize)
    (size : pairSize x.opc = some sz) :
    StpPost.exec.prog x = strVectorPairProg .postIndexed sz x.rn x.rt.toFin x.rt2.toFin
      (pairOffset sz x.imm) := by
  rw [storePairPost_eq, size]

/-- The pre-indexed vector STP program rejects a reserved size and otherwise uses the scaled pair offset. -/
theorem storePairPre_eq (x : StpPre.Fields) :
    StpPre.exec.prog x =
      match pairSize x.opc with
      | none => Prog.raise (fun _ => .Error_Undefined ())
      | some sz => strVectorPairProg .preIndexed sz x.rn x.rt.toFin x.rt2.toFin
          (pairOffset sz x.imm) := rfl

/-- With a decoded size, pre-indexed STP stores the two vector registers in field order. -/
theorem stpPre_program (x : StpPre.Fields) (sz : VectorPairSize)
    (size : pairSize x.opc = some sz) :
    StpPre.exec.prog x = strVectorPairProg .preIndexed sz x.rn x.rt.toFin x.rt2.toFin
      (pairOffset sz x.imm) := by
  rw [storePairPre_eq, size]

end IsaWitness.Release.Export.TwoRunSimdSteps
end
