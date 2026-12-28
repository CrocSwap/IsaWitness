/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part07_0 : List Form :=
  [.uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating,
   .shl_advsimd_aarch64_instrs_vector_shift_left_sisd,
   .shl_advsimd_aarch64_instrs_vector_shift_left_simd,
   .shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift,
   .shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int]

private theorem part07_0_ok : Checked part07_0 := by
  refine cons Forms.VectorArithmetic.UhaddVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.ShlScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.ShlVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.Shll.data rfl ?_ <|
    cons Forms.VectorArithmetic.ShsubVector.data rfl ?_ nil
  direct_walk

def part07_1 : List Form :=
  [.uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int,
   .sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd,
   .sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd,
   .sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1,
   .sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2]

private theorem part07_1_ok : Checked part07_1 := by
  refine cons Forms.VectorArithmetic.UhsubVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SliScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SliVector.data rfl ?_ <|
    cons Forms.Crypto.SM3PARTW1.data rfl ?_ <|
    cons Forms.Crypto.SM3PARTW2.data rfl ?_ nil
  direct_walk

def part07_2 : List Form :=
  [.sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1,
   .sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a,
   .sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b,
   .sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a,
   .sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b]

private theorem part07_2_ok : Checked part07_2 := by
  refine cons Forms.Crypto.SM3SS1.data rfl ?_ <|
    cons Forms.Crypto.SM3TT1A.data rfl ?_ <|
    cons Forms.Crypto.SM3TT1B.data rfl ?_ <|
    cons Forms.Crypto.SM3TT2A.data rfl ?_ <|
    cons Forms.Crypto.SM3TT2B.data rfl ?_ nil
  direct_walk

def part07_3 : List Form :=
  [.sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc,
   .sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey,
   .smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single,
   .smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single,
   .umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single]

private theorem part07_3_ok : Checked part07_3 := by
  refine cons Forms.Crypto.SM4E.data rfl ?_ <|
    cons Forms.Crypto.SM4EKEY.data rfl ?_ <|
    cons Forms.VectorArithmetic.SmaxVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SminVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UmaxVector.data rfl ?_ nil
  direct_walk

def part07_4 : List Form :=
  [.umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single,
   .smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair,
   .sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair,
   .umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair,
   .uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair]

private theorem part07_4_ok : Checked part07_4 := by
  refine cons Forms.VectorArithmetic.UminVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.Smaxp.data rfl ?_ <|
    cons Forms.VectorArithmetic.Sminp.data rfl ?_ <|
    cons Forms.VectorArithmetic.Umaxp.data rfl ?_ <|
    cons Forms.VectorArithmetic.Uminp.data rfl ?_ nil
  direct_walk

def part07_5 : List Form :=
  [.smaxv_advsimd_aarch64_instrs_vector_reduce_int_max,
   .sminv_advsimd_aarch64_instrs_vector_reduce_int_max,
   .umaxv_advsimd_aarch64_instrs_vector_reduce_int_max,
   .uminv_advsimd_aarch64_instrs_vector_reduce_int_max,
   .smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum]

private theorem part07_5_ok : Checked part07_5 := by
  refine cons Forms.VectorArithmetic.Smaxv.data rfl ?_ <|
    cons Forms.VectorArithmetic.Sminv.data rfl ?_ <|
    cons Forms.VectorArithmetic.Umaxv.data rfl ?_ <|
    cons Forms.VectorArithmetic.Uminv.data rfl ?_ <|
    cons Forms.VectorArithmetic.SmlalVector.data rfl ?_ nil
  direct_walk

def part07_6 : List Form :=
  [.smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
   .umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
   .umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
   .smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long,
   .smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long]

private theorem part07_6_ok : Checked part07_6 := by
  refine cons Forms.VectorArithmetic.SmlslVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UmlalVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UmlslVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SmlalElement.data rfl ?_ <|
    cons Forms.VectorArithmetic.SmlslElement.data rfl ?_ nil
  direct_walk

def part07_7 : List Form :=
  [.umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long,
   .umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long,
   .smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed,
   .smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product,
   .umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product]

private theorem part07_7_ok : Checked part07_7 := by
  refine cons Forms.VectorArithmetic.UmlalElement.data rfl ?_ <|
    cons Forms.VectorArithmetic.UmlslElement.data rfl ?_ <|
    cons Forms.VectorTransfer.Smov.data rfl ?_ <|
    cons Forms.VectorArithmetic.SmullVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UmullVector.data rfl ?_ nil
  direct_walk

def group07 : List Form :=
  part07_0 ++ part07_1 ++ part07_2 ++ part07_3 ++ part07_4 ++ part07_5 ++ part07_6 ++ part07_7

theorem group07_ok : Checked group07 :=
  append (append (append (append (append (append (append (part07_0_ok) part07_1_ok) part07_2_ok) part07_3_ok) part07_4_ok) part07_5_ok) part07_6_ok) part07_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
