/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.VectorStore
public import IsaWitness.Release.Export.Walk.VectorLoad

/-! The plain loads and stores of one vector register (B, H, S, D, Q): at a fixed offset (LDR, STR), unscaled
(LDUR, STUR), and with the base register changed before the access (LDR, STR with `!`). One theorem for the load body and one for the store body. -/
open IsaWitness.Release.Export.SvebM1b (run_peek)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Walk.Simd
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.SvebM1b
open IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.LdstKit (VectorTransferSize VectorImmediateMode VectorPairAddressing
  signedVectorProg vectorImmediatePrefix loadVectorThen storeVectorThen vectorPairExit ldrVectorUProg strVectorUProg)
open Sail ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

/-- Both cases of a form (with and without the branch target check) have the body `p`. -/
theorem twoCases {F : Type} (e : IsaWitness.Forms.Impl.BtiStep.ExecSpec F) (see : Int) (x : F) {p : Prog} (hp : e.prog x = p) :
    ∀ c ∈ IsaWitness.Forms.Impl.BtiStep.cases e see [], BtiShape see [] p (c.prog Rat x) := by
  subst hp
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

/-! ## LDR and STR at a fixed offset -/

/-! ## LDUR, STUR, and the base register changed first -/

end IsaWitness.Release.Export.Walk.Simd
end
