/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part10_0 : List Form :=
  [.sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd,
   .sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd,
   .srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding,
   .urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding,
   .sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd]

private theorem part10_0_ok : Checked part10_0 := by
  refine cons Forms.VectorArithmetic.SqxtunScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SqxtunVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SrhaddVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UrhaddVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SriScalar.data rfl ?_ nil
  direct_walk

def part10_1 : List Form :=
  [.sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd,
   .srshr_advsimd_aarch64_instrs_vector_shift_right_sisd,
   .srshr_advsimd_aarch64_instrs_vector_shift_right_simd,
   .srsra_advsimd_aarch64_instrs_vector_shift_right_sisd,
   .srsra_advsimd_aarch64_instrs_vector_shift_right_simd]

private theorem part10_1_ok : Checked part10_1 := by
  refine cons Forms.VectorArithmetic.SriVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SrshrScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SrshrVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SrsraScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SrsraVector.data rfl ?_ nil
  direct_walk

def part10_2 : List Form :=
  [.sshr_advsimd_aarch64_instrs_vector_shift_right_sisd,
   .sshr_advsimd_aarch64_instrs_vector_shift_right_simd,
   .ssra_advsimd_aarch64_instrs_vector_shift_right_sisd,
   .ssra_advsimd_aarch64_instrs_vector_shift_right_simd,
   .urshr_advsimd_aarch64_instrs_vector_shift_right_sisd]

private theorem part10_2_ok : Checked part10_2 := by
  refine cons Forms.VectorArithmetic.SshrScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SshrVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SsraScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SsraVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UrshrScalar.data rfl ?_ nil
  direct_walk

def part10_3 : List Form :=
  [.urshr_advsimd_aarch64_instrs_vector_shift_right_simd,
   .ursra_advsimd_aarch64_instrs_vector_shift_right_sisd,
   .ursra_advsimd_aarch64_instrs_vector_shift_right_simd,
   .ushr_advsimd_aarch64_instrs_vector_shift_right_sisd,
   .ushr_advsimd_aarch64_instrs_vector_shift_right_simd]

private theorem part10_3_ok : Checked part10_3 := by
  refine cons Forms.VectorArithmetic.UrshrVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UrsraScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UrsraVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UshrScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UshrVector.data rfl ?_ nil
  direct_walk

def part10_4 : List Form :=
  [.usra_advsimd_aarch64_instrs_vector_shift_right_sisd,
   .usra_advsimd_aarch64_instrs_vector_shift_right_simd,
   .sshll_advsimd_aarch64_instrs_vector_shift_left_long,
   .ushll_advsimd_aarch64_instrs_vector_shift_left_long,
   .st64b_aarch64_instrs_memory_atomicops_st_acc_st64b]

private theorem part10_4_ok : Checked part10_4 := by
  refine cons Forms.VectorArithmetic.UsraScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UsraVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.Sshll.data rfl ?_ <|
    cons Forms.VectorArithmetic.Ushll.data rfl ?_ <|
    cons Forms.LoadStore.St64b.data rfl ?_ nil
  direct_walk

def part10_5 : List Form :=
  [.st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv,
   .st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0,
   .sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp,
   .usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp,
   .suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd]

private theorem part10_5_ok : Checked part10_5 := by
  refine cons Forms.LoadStore.St64bv.data rfl ?_ <|
    cons Forms.LoadStore.St64bv0.data rfl ?_ <|
    cons Forms.VectorArithmetic.SudotElement.data rfl ?_ <|
    cons Forms.VectorArithmetic.UsdotElement.data rfl ?_ <|
    cons Forms.VectorArithmetic.SuqaddScalar.data rfl ?_ nil
  direct_walk

def part10_6 : List Form :=
  [.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd,
   .usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd,
   .usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd,
   .tbl_advsimd_aarch64_instrs_vector_transfer_vector_table,
   .tbx_advsimd_aarch64_instrs_vector_transfer_vector_table]

private theorem part10_6_ok : Checked part10_6 := by
  refine cons Forms.VectorArithmetic.SuqaddVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UsqaddScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.UsqaddVector.data rfl ?_ <|
    cons Forms.VectorTransfer.Tbl.data rfl ?_ <|
    cons Forms.VectorTransfer.Tbx.data rfl ?_ nil
  direct_walk

def part10_7 : List Form :=
  [.trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose,
   .trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose,
   .umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned,
   .urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int,
   .ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int]

private theorem part10_7_ok : Checked part10_7 := by
  refine cons Forms.VectorPermute.Trn1.data rfl ?_ <|
    cons Forms.VectorPermute.Trn2.data rfl ?_ <|
    cons Forms.VectorTransfer.Umov.data rfl ?_ <|
    cons Forms.VectorArithmetic.Urecpe.data rfl ?_ <|
    cons Forms.VectorArithmetic.Ursqrte.data rfl ?_ nil
  direct_walk

def group10 : List Form :=
  part10_0 ++ part10_1 ++ part10_2 ++ part10_3 ++ part10_4 ++ part10_5 ++ part10_6 ++ part10_7

theorem group10_ok : Checked group10 :=
  append (append (append (append (append (append (append (part10_0_ok) part10_1_ok) part10_2_ok) part10_3_ok) part10_4_ok) part10_5_ok) part10_6_ok) part10_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
