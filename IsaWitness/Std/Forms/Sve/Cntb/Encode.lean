/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.RangedBtiStep
import all IsaWitness.Std.Kit.RangedBtiStep
public import IsaWitness.Std.Base.Decode.FixedBits
public import IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.Defs

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Cntb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Decode
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private theorem field_imm4 (x : Fields) :
    (encode x).extractLsb' 16 4 = x.imm4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_pattern (x : Fields) :
    (encode x).extractLsb' 5 5 = x.pattern := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rd (x : Fields) :
    (encode x).extractLsb' 0 5 = x.rd := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& 0xfff0fc00#32 = 0x0420e000#32 := by
  show encode x &&& 0xfff0fc00#32 = 0x420e000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_imm4 := field_imm4 x
  rw [h, field_imm4] at h_imm4
  have h_pattern := field_pattern x
  rw [h, field_pattern] at h_pattern
  have h_rd := field_rd x
  rw [h, field_rd] at h_rd
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& 0xfff0fc00#32 = 0x0420e000#32) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 16 4, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xfff0fc00#32 = 0x420e000#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

end IsaWitness.Std.Forms.Sve.Cntb
end
