/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Walk.OpStepVectorLoadPair
public import IsaWitness.Release.Export.Walk.VectorLoad

/-! Vector LDP that moves the address register before or after the access, and vector LDR and STR that move it before: facts for the step. Facts about Arm alone. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunMoved
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms SimdFpPair
open IsaWitness.Forms.Impl.LdstKit
open IsaWitness.Release.Export.SvebM1b (BtiShape)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem ldpPost_program (f : LdpPost.Fields) (sz : VectorPairSize)
    (size : pairSize f.opc = some sz) (ne : duplicates f.rt f.rt2 = false) (bti : Bool) :
    LdpPost.program bti f = EodCases.eodW bti
      (ldrVectorPairProg .postIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) false) := by
  unfold LdpPost.program pairDecodeProg
  rw [size]
  simp only [ne, pairOverlap, Bool.false_eq_true, ite_false]
  rfl

theorem ldpPostShape (f : LdpPost.Fields) (sz : VectorPairSize)
    (size : pairSize f.opc = some sz) (ne : duplicates f.rt f.rt2 = false) :
    ∀ c ∈ LdpPost.data.cases, BtiShape LdpPost.form.seeIndex []
      (ldrVectorPairProg .postIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) false) (c.prog Rat f) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, congrArg (IsaWitness.Std.BtiStep.decodePrefix LdpPost.form.seeIndex []) (ldpPost_program f sz size ne false)⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, congrArg (IsaWitness.Std.BtiStep.decodePrefix LdpPost.form.seeIndex []) (ldpPost_program f sz size ne true)⟩
  · cases h

theorem ldpPre_program (f : LdpPre.Fields) (sz : VectorPairSize)
    (size : pairSize f.opc = some sz) (ne : duplicates f.rt f.rt2 = false) (bti : Bool) :
    LdpPre.program bti f = EodCases.eodW bti
      (ldrVectorPairProg .preIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) false) := by
  unfold LdpPre.program pairDecodeProg
  rw [size]
  simp only [ne, pairOverlap, Bool.false_eq_true, ite_false]
  rfl

theorem ldpPreShape (f : LdpPre.Fields) (sz : VectorPairSize)
    (size : pairSize f.opc = some sz) (ne : duplicates f.rt f.rt2 = false) :
    ∀ c ∈ LdpPre.data.cases, BtiShape LdpPre.form.seeIndex []
      (ldrVectorPairProg .preIndexed sz f.rn f.rt.toFin f.rt2.toFin (pairOffset sz f.imm) false) (c.prog Rat f) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, congrArg (IsaWitness.Std.BtiStep.decodePrefix LdpPre.form.seeIndex []) (ldpPre_program f sz size ne false)⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, congrArg (IsaWitness.Std.BtiStep.decodePrefix LdpPre.form.seeIndex []) (ldpPre_program f sz size ne true)⟩
  · cases h

theorem ldrPre_program (f : SimdFpImmediate.LdrPre.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz) :
    SimdFpImmediate.LdrPre.program f = signedVectorProg .preIndexed sz true f.rn f.rt.toFin (sign_extend f.imm 64) := by
  unfold SimdFpImmediate.LdrPre.program
  rw [size]
  rfl

theorem ldrPreShape (f : SimdFpImmediate.LdrPre.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz) :
    ∀ c ∈ SimdFpImmediate.LdrPre.data.cases, BtiShape SimdFpImmediate.LdrPre.form.seeIndex []
      (signedVectorProg .preIndexed sz true f.rn f.rt.toFin (sign_extend f.imm 64)) (c.prog Rat f) := by
  intro c hc
  rw [← ldrPre_program f sz size]
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

theorem strPre_program (f : SimdFpImmediate.StrPre.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz) :
    SimdFpImmediate.StrPre.program f = signedVectorProg .preIndexed sz false f.rn f.rt.toFin (sign_extend f.imm 64) := by
  unfold SimdFpImmediate.StrPre.program
  rw [size]
  rfl

theorem strPreShape (f : SimdFpImmediate.StrPre.Fields) (sz : VectorTransferSize)
    (size : SimdFpUnsigned.transferSize f.high f.size = some sz) :
    ∀ c ∈ SimdFpImmediate.StrPre.data.cases, BtiShape SimdFpImmediate.StrPre.form.seeIndex []
      (signedVectorProg .preIndexed sz false f.rn f.rt.toFin (sign_extend f.imm 64)) (c.prog Rat f) := by
  intro c hc
  rw [← strPre_program f sz size]
  rcases List.mem_cons.mp hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨true, rfl⟩
  · cases h

end IsaWitness.Release.Export.TwoRunMoved
end
