/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part00_0 : List Form :=
  [.abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd,
   .abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd,
   .neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd,
   .neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd,
   .add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd]

private theorem part00_0_ok : Checked part00_0 := by
  refine cons Forms.VectorArithmetic.AbsScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.AbsVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.NegScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.NegVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.AddScalar.data rfl ?_ nil
  direct_walk

def part00_1 : List Form :=
  [.add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
   .sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd,
   .sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
   .addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow,
   .raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow]

private theorem part00_1_ok : Checked part00_1 := by
  refine cons Forms.VectorArithmetic.AddVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SubScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.SubVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.Addhn.data rfl ?_ <|
    cons Forms.VectorArithmetic.Raddhn.data rfl ?_ nil
  direct_walk

def part00_2 : List Form :=
  [.rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow,
   .subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow,
   .addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair,
   .addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd,
   .addv_advsimd_aarch64_instrs_vector_reduce_add_simd]

private theorem part00_2_ok : Checked part00_2 := by
  refine cons Forms.VectorArithmetic.Rsubhn.data rfl ?_ <|
    cons Forms.VectorArithmetic.Subhn.data rfl ?_ <|
    cons Forms.VectorArithmetic.AddpVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.AddpScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.Addv.data rfl ?_ nil
  direct_walk

def part00_3 : List Form :=
  [.aesd_advsimd_aarch64_instrs_vector_crypto_aes_round,
   .aese_advsimd_aarch64_instrs_vector_crypto_aes_round,
   .aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix,
   .aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix,
   .and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr]

private theorem part00_3_ok : Checked part00_3 := by
  refine cons Forms.Crypto.AESD.data rfl ?_ <|
    cons Forms.Crypto.AESE.data rfl ?_ <|
    cons Forms.Crypto.AESIMC.data rfl ?_ <|
    cons Forms.Crypto.AESMC.data rfl ?_ <|
    cons Forms.VectorLogical.And.data rfl ?_ nil
  direct_walk

def part00_4 : List Form :=
  [.bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
   .orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
   .orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr,
   .bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax,
   .bic_advsimd_imm_aarch64_instrs_vector_logical]

private theorem part00_4_ok : Checked part00_4 := by
  refine cons Forms.VectorLogical.BicReg.data rfl ?_ <|
    cons Forms.VectorLogical.Orn.data rfl ?_ <|
    cons Forms.VectorLogical.OrrReg.data rfl ?_ <|
    cons Forms.Crypto.BCAX.data rfl ?_ <|
    cons Forms.VectorLogical.BicImm.data rfl ?_ nil
  direct_walk

def part00_5 : List Form :=
  [.movi_advsimd_aarch64_instrs_vector_logical,
   .mvni_advsimd_aarch64_instrs_vector_logical,
   .orr_advsimd_imm_aarch64_instrs_vector_logical,
   .bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
   .bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor]

private theorem part00_5_ok : Checked part00_5 := by
  refine cons Forms.VectorLogical.Movi.data rfl ?_ <|
    cons Forms.VectorLogical.Mvni.data rfl ?_ <|
    cons Forms.VectorLogical.OrrImm.data rfl ?_ <|
    cons Forms.VectorLogical.Bif.data rfl ?_ <|
    cons Forms.VectorLogical.Bit.data rfl ?_ nil
  direct_walk

def part00_6 : List Form :=
  [.bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
   .eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor,
   .cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz,
   .clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz,
   .cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd]

private theorem part00_6_ok : Checked part00_6 := by
  refine cons Forms.VectorLogical.Bsl.data rfl ?_ <|
    cons Forms.VectorLogical.Eor.data rfl ?_ <|
    cons Forms.VectorArithmetic.Cls.data rfl ?_ <|
    cons Forms.VectorArithmetic.Clz.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmeqZeroScalar.data rfl ?_ nil
  direct_walk

def part00_7 : List Form :=
  [.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd,
   .cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd,
   .cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd,
   .cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd,
   .cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd]

private theorem part00_7_ok : Checked part00_7 := by
  refine cons Forms.VectorArithmetic.CmeqZero.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmgeZeroScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmgeZero.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmgtZeroScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmgtZero.data rfl ?_ nil
  direct_walk

def group00 : List Form :=
  part00_0 ++ part00_1 ++ part00_2 ++ part00_3 ++ part00_4 ++ part00_5 ++ part00_6 ++ part00_7

theorem group00_ok : Checked group00 :=
  append (append (append (append (append (append (append (part00_0_ok) part00_1_ok) part00_2_ok) part00_3_ok) part00_4_ok) part00_5_ok) part00_6_ok) part00_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
