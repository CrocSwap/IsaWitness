/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part09_0 : List Form :=
  [.sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
   .sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
   .srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
   .srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
   .sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd]

private theorem part09_0_ok : Checked part09_0 := by
  refine cons Forms.VectorArithmetic.SqshlScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqshlVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SrshlScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SrshlVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SshlScalar.data rfl ?_ nil
  direct_walk

def part09_1 : List Form :=
  [.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
   .uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
   .uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
   .uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
   .uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd]

private theorem part09_1_ok : Checked part09_1 := by
  refine cons Forms.VectorArithmetic.SshlVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqrshlScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqrshlVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqshlScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqshlVector.data rfl ?_ nil
  direct_walk

def part09_2 : List Form :=
  [.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
   .urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
   .ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
   .ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
   .sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd]

private theorem part09_2_ok : Checked part09_2 := by
  refine cons Forms.VectorArithmetic.UrshlScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UrshlVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UshlScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.Ushl.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrshrnScalar.data rfl ?_ nil
  direct_walk

def part09_3 : List Form :=
  [.sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
   .sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd,
   .sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
   .uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd,
   .uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd]

private theorem part09_3_ok : Checked part09_3 := by
  refine cons Forms.VectorArithmetic.SqrshrnVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqshrnScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqshrnVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqrshrnScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqrshrnVector.data rfl ?_ nil
  direct_walk

def part09_4 : List Form :=
  [.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd,
   .uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
   .sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd,
   .sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd,
   .sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd]

private theorem part09_4_ok : Checked part09_4 := by
  refine cons Forms.VectorArithmetic.UqshrnScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqshrnVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrshrunScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqrshrunVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqshrunScalar.data rfl ?_ nil
  direct_walk

def part09_5 : List Form :=
  [.sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd,
   .sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd,
   .sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd,
   .sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd,
   .sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd]

private theorem part09_5_ok : Checked part09_5 := by
  refine cons Forms.VectorArithmetic.SqshrunVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqshlImmediateScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqshlImmediateVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqshluImmediateScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqshluImmediateVector.data rfl ?_ nil
  direct_walk

def part09_6 : List Form :=
  [.uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd,
   .uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd,
   .sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd,
   .sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd,
   .uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd]

private theorem part09_6_ok : Checked part09_6 := by
  refine cons Forms.VectorArithmetic.UqshlImmediateScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqshlImmediateVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqsubScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqsubVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqsubScalar.data rfl ?_ nil
  direct_walk

def part09_7 : List Form :=
  [.uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd,
   .sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd,
   .sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd,
   .uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd,
   .uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd]

private theorem part09_7_ok : Checked part09_7 := by
  refine cons Forms.VectorArithmetic.UqsubVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqxtnScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqxtnVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqxtnScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UqxtnVector.data rfl ?_ nil
  direct_walk

def group09 : List Form :=
  part09_0 ++ part09_1 ++ part09_2 ++ part09_3 ++ part09_4 ++ part09_5 ++ part09_6 ++ part09_7

theorem group09_ok : Checked group09 :=
  append (append (append (append (append (append (append (part09_0_ok) part09_1_ok) part09_2_ok) part09_3_ok) part09_4_ok) part09_5_ok) part09_6_ok) part09_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
