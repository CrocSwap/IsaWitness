/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Fields
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Fields

public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private theorem field_rm (x : Fields) :
    (encode x).extractLsb' 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_pg (x : Fields) :
    (encode x).extractLsb' 10 3 = x.pg := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) :
    (encode x).extractLsb' 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_zt (x : Fields) :
    (encode x).extractLsb' 0 5 = x.zt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& 0xffe0e000#32 = 0xa4004000#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_pg := field_pg x
  rw [h, field_pg] at h_pg
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_zt := field_zt x
  rw [h, field_zt] at h_zt
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& 0xffe0e000#32 = 0xa4004000#32) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 16 5, word.extractLsb' 10 3, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

end IsaWitness.Std.Forms.Sve.Ld1bBr
end
