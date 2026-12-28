/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part08_0 : List Form :=
  [.smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long,
   .umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long,
   .sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd,
   .sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd,
   .sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd]

private theorem part08_0_ok : Checked part08_0 := by
  refine cons Forms.VectorArithmetic.SmullElement.data rfl ?_ <|
    cons Forms.VectorArithmetic.UmullElement.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqabsScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqabsVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqnegScalar.data rfl ?_ nil
  direct_walk

def part08_1 : List Form :=
  [.sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd,
   .sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd,
   .sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd,
   .uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd,
   .uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd]

private theorem part08_1_ok : Checked part08_1 := by
  refine cons Forms.VectorArithmetic.SqnegVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqaddScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqaddVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqaddScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqaddVector.data rfl ?_ nil
  direct_walk

def part08_2 : List Form :=
  [.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd,
   .sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd,
   .sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd,
   .sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd,
   .sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd]

private theorem part08_2_ok : Checked part08_2 := by
  refine cons Forms.VectorArithmetic.SqdmlalIndexedScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmlalIndexedVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmlslIndexedScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmlslIndexedVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmlalScalar.data rfl ?_ nil
  direct_walk

def part08_3 : List Form :=
  [.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd,
   .sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd,
   .sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd,
   .sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd,
   .sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd]

private theorem part08_3_ok : Checked part08_3 := by
  refine cons Forms.VectorArithmetic.SqdmlalVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmlslScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmlslVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmulhScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmulhVector.data rfl ?_ nil
  direct_walk

def part08_4 : List Form :=
  [.sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd,
   .sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd,
   .sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd,
   .sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd,
   .sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd]

private theorem part08_4_ok : Checked part08_4 := by
  refine cons Forms.VectorArithmetic.SqrdmulhScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrdmulhVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmulhElementScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmulhElementVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrdmulhElementScalar.data rfl ?_ nil
  direct_walk

def part08_5 : List Form :=
  [.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd,
   .sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd,
   .sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd,
   .sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd,
   .sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd]

private theorem part08_5_ok : Checked part08_5 := by
  refine cons Forms.VectorArithmetic.SqrdmulhElementVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmullScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmullVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmullIndexedScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqdmullIndexedVector.data rfl ?_ nil
  direct_walk

def part08_6 : List Form :=
  [.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd,
   .sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd,
   .sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd,
   .sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd,
   .sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd]

private theorem part08_6_ok : Checked part08_6 := by
  refine cons Forms.VectorArithmetic.SqrdmlahScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrdmlahVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrdmlshScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrdmlshVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrdmlahElementScalar.data rfl ?_ nil
  direct_walk

def part08_7 : List Form :=
  [.sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd,
   .sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd,
   .sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd,
   .sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
   .sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd]

private theorem part08_7_ok : Checked part08_7 := by
  refine cons Forms.VectorArithmetic.SqrdmlahElementVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrdmlshElementScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrdmlshElementVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrshlScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrshlVector.data rfl ?_ nil
  direct_walk

def group08 : List Form :=
  part08_0 ++ part08_1 ++ part08_2 ++ part08_3 ++ part08_4 ++ part08_5 ++ part08_6 ++ part08_7

theorem group08_ok : Checked group08 :=
  append (append (append (append (append (append (append (part08_0_ok) part08_1_ok) part08_2_ok) part08_3_ok) part08_4_ok) part08_5_ok) part08_6_ok) part08_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
