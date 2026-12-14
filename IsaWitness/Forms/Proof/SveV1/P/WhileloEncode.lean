/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Proof.SveV1.P.WhileloData

public section
namespace IsaWitness.Std.SveV1.Whilelo
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000

theorem field_size (x : Fields) :
    (encode x).extractLsb' 22 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem field_rm (x : Fields) :
    (encode x).extractLsb' 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem field_sf (x : Fields) :
    (encode x).extractLsb' 12 1 = x.sf := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem field_rn (x : Fields) :
    (encode x).extractLsb' 5 5 = x.rn := by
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

theorem encode_mask (x : Fields) : encode x &&& 0xff20ec10#32 = 0x25200c00#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_size := field_size x
  rw [h, field_size] at h_size
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_sf := field_sf x
  rw [h, field_sf] at h_sf
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_pd := field_pd x
  rw [h, field_pd] at h_pd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& 0xff20ec10#32 = 0x25200c00#32) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 22 2, word.extractLsb' 16 5,
    word.extractLsb' 12 1, word.extractLsb' 5 5, word.extractLsb' 0 4⟩, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem field_op11 (x : Fields) : (encode x).extractLsb' 11 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst i
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp (config := {decide := true})


theorem field_op10 (x : Fields) : (encode x).extractLsb' 10 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst i
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp (config := {decide := true})


theorem field_op4 (x : Fields) : (encode x).extractLsb' 4 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have : i = 0 := by omega
  subst i
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp (config := {decide := true})

end IsaWitness.Std.SveV1.Whilelo
