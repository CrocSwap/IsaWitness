/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Dup.Fields
import all IsaWitness.Std.Forms.Sve.Dup.Fields

public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private theorem field_size (x : Fields) :
    (encode x).extractLsb' 22 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) :
    (encode x).extractLsb' 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_zd (x : Fields) :
    (encode x).extractLsb' 0 5 = x.zd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& 0xff3ffc00#32 = 0x5203800#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_size := field_size x
  rw [h, field_size] at h_size
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_zd := field_zd x
  rw [h, field_zd] at h_zd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& 0xff3ffc00#32 = 0x5203800#32) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 22 2, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

end IsaWitness.Std.Forms.Sve.Dup
end
