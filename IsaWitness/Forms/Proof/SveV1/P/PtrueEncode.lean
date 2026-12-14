/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.PtrueData

public section
namespace IsaWitness.Std.SveV1.Ptrue
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

theorem field_size (x : Fields) :
    (encode x).extractLsb' 22 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem field_pattern (x : Fields) :
    (encode x).extractLsb' 5 5 = x.pattern := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem field_pd (x : Fields) :
    (encode x).extractLsb' 0 4 = x.pd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& 0xff3ffc10#32 = 0x2518e000#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_size := field_size x
  rw [h, field_size] at h_size
  have h_pattern := field_pattern x
  rw [h, field_pattern] at h_pattern
  have h_pd := field_pd x
  rw [h, field_pd] at h_pd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& 0xff3ffc10#32 = 0x2518e000#32) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 22 2, word.extractLsb' 5 5, word.extractLsb' 0 4⟩, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem field_op (x : Fields) : (encode x).extractLsb' 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst i
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp (config := {decide := true})

end IsaWitness.Std.SveV1.Ptrue
