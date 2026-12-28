/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part05_0 : List Form :=
  [.st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
   .st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
   .st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
   .st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
   .st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb]

private theorem part05_0_ok : Checked part05_0 := by
  refine cons Forms.SimdStructure.St1.data rfl ?_ <|
    cons Forms.SimdStructure.St1MultiplePost.data rfl ?_ <|
    cons Forms.SimdStructure.St2.data rfl ?_ <|
    cons Forms.SimdStructure.St2MultiplePost.data rfl ?_ <|
    cons Forms.SimdStructure.St3.data rfl ?_ nil
  direct_walk

def part05_1 : List Form :=
  [.st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
   .st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
   .st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
   .ld64b_aarch64_instrs_memory_atomicops_ld_acc,
   .ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered]

private theorem part05_1_ok : Checked part05_1 := by
  refine cons Forms.SimdStructure.St3MultiplePost.data rfl ?_ <|
    cons Forms.SimdStructure.St4.data rfl ?_ <|
    cons Forms.SimdStructure.St4MultiplePost.data rfl ?_ <|
    cons Forms.LoadStore.Ld64b.data rfl ?_ <|
    cons Forms.SimdFpOrdered.Ldapur.data rfl ?_ nil
  direct_walk

def part05_2 : List Form :=
  [.stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered,
   .mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum,
   .mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum,
   .mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int,
   .mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int]

private theorem part05_2_ok : Checked part05_2 := by
  refine cons Forms.SimdFpOrdered.Stlur.data rfl ?_ <|
    cons Forms.VectorArithmetic.MlaVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.MlsVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.MlaElement.data rfl ?_ <|
    cons Forms.VectorArithmetic.MlsElement.data rfl ?_ nil
  direct_walk

def part05_3 : List Form :=
  [.mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product,
   .pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product,
   .mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int,
   .not_advsimd_aarch64_instrs_vector_arithmetic_unary_not,
   .pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly]

private theorem part05_3_ok : Checked part05_3 := by
  refine cons Forms.VectorArithmetic.MulVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.PmulVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.MulElement.data rfl ?_ <|
    cons Forms.VectorLogical.Not.data rfl ?_ <|
    cons Forms.Crypto.PMULL.data rfl ?_ nil
  direct_walk

def part05_4 : List Form :=
  [.rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1,
   .rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit,
   .rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev,
   .rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev,
   .rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev]

private theorem part05_4_ok : Checked part05_4 := by
  refine cons Forms.Crypto.RAX1.data rfl ?_ <|
    cons Forms.VectorArithmetic.Rbit.data rfl ?_ <|
    cons Forms.VectorArithmetic.Rev16.data rfl ?_ <|
    cons Forms.VectorArithmetic.Rev32.data rfl ?_ <|
    cons Forms.VectorArithmetic.Rev64.data rfl ?_ nil
  direct_walk

def part05_5 : List Form :=
  [.rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical,
   .shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical,
   .saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff,
   .sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff,
   .uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff]

private theorem part05_5_ok : Checked part05_5 := by
  refine cons Forms.VectorArithmetic.Rshrn.data rfl ?_ <|
    cons Forms.VectorArithmetic.Shrn.data rfl ?_ <|
    cons Forms.VectorArithmetic.SabaVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SabdVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UabaVector.data rfl ?_ nil
  direct_walk

def part05_6 : List Form :=
  [.uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff,
   .sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff,
   .sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff,
   .uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff,
   .uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff]

private theorem part05_6_ok : Checked part05_6 := by
  refine cons Forms.VectorArithmetic.UabdVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SabalVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SabdlVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UabalVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UabdlVector.data rfl ?_ nil
  direct_walk

def part05_7 : List Form :=
  [.sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise,
   .saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise,
   .uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise,
   .uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise,
   .saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long]

private theorem part05_7_ok : Checked part05_7 := by
  refine cons Forms.VectorArithmetic.Sadalp.data rfl ?_ <|
    cons Forms.VectorArithmetic.Saddlp.data rfl ?_ <|
    cons Forms.VectorArithmetic.Uadalp.data rfl ?_ <|
    cons Forms.VectorArithmetic.Uaddlp.data rfl ?_ <|
    cons Forms.VectorArithmetic.Saddl.data rfl ?_ nil
  direct_walk

def group05 : List Form :=
  part05_0 ++ part05_1 ++ part05_2 ++ part05_3 ++ part05_4 ++ part05_5 ++ part05_6 ++ part05_7

theorem group05_ok : Checked group05 :=
  append (append (append (append (append (append (append (part05_0_ok) part05_1_ok) part05_2_ok) part05_3_ok) part05_4_ok) part05_5_ok) part05_6_ok) part05_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
