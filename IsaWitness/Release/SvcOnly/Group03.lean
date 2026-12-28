/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part03_0 : List Form :=
  [.fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd,
   .fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
   .fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd,
   .fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd,
   .fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow]

private theorem part03_0_ok : Checked part03_0 := by
  refine cons Forms.ScalarFP.FcvtzuHalfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtzuFullScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtzuHalfVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtzuFullVector.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtn.data rfl ?_ nil
  direct_walk

def part03_1 : List Form :=
  [.fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd,
   .fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd,
   .fcvtzs_float_fix_aarch64_instrs_float_convert_fix,
   .fcvtzu_float_fix_aarch64_instrs_float_convert_fix,
   .scvtf_float_fix_aarch64_instrs_float_convert_fix]

private theorem part03_1_ok : Checked part03_1 := by
  refine cons Forms.ScalarFP.FcvtxnScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtxnVector.data rfl ?_ <|
    cons Forms.ScalarFP.ToIntScaled.Fcvtzs.data rfl ?_ <|
    cons Forms.ScalarFP.ToIntScaled.Fcvtzu.data rfl ?_ <|
    cons Forms.ScalarFP.FromIntScaled.Scvtf.data rfl ?_ nil
  direct_walk

def part03_2 : List Form :=
  [.ucvtf_float_fix_aarch64_instrs_float_convert_fix,
   .fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd,
   .fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd,
   .fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd,
   .fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd]

private theorem part03_2_ok : Checked part03_2 := by
  refine cons Forms.ScalarFP.FromIntScaled.Ucvtf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.data rfl ?_ <|
    cons Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.data rfl ?_ <|
    cons Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.data rfl ?_ <|
    cons Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.data rfl ?_ nil
  direct_walk

def part03_3 : List Form :=
  [.fmov_advsimd_aarch64_instrs_vector_fp16_movi,
   .fmov_advsimd_aarch64_instrs_vector_logical,
   .frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64,
   .frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64,
   .frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64]

private theorem part03_3_ok : Checked part03_3 := by
  refine cons Forms.VectorLogical.FmovHalfImmediate.data rfl ?_ <|
    cons Forms.VectorLogical.FmovImmediate.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegralN.Frint32x.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegralN.Frint32z.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegralN.Frint64x.data rfl ?_ nil
  direct_walk

def part03_4 : List Form :=
  [.frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64,
   .frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64,
   .frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64,
   .frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64,
   .frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64]

private theorem part03_4_ok : Checked part03_4 := by
  refine cons Forms.ScalarFP.SimdRoundIntegralN.Frint64z.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.data rfl ?_ nil
  direct_walk

def part03_5 : List Form :=
  [.frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round,
   .frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round,
   .frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round,
   .frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round,
   .frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round]

private theorem part03_5_ok : Checked part03_5 := by
  refine cons Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintAVector.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintIVector.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.data rfl ?_ nil
  direct_walk

def part03_6 : List Form :=
  [.frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round,
   .frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round,
   .frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round,
   .frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round,
   .frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round]

private theorem part03_6_ok : Checked part03_6 := by
  refine cons Forms.ScalarFP.SimdRoundIntegral.FrintMVector.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintNVector.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintPVector.data rfl ?_ nil
  direct_walk

def part03_7 : List Form :=
  [.frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round,
   .frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round,
   .frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round,
   .frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round,
   .frinta_float_aarch64_instrs_float_arithmetic_round_frint]

private theorem part03_7_ok : Checked part03_7 := by
  refine cons Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintXVector.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdRoundIntegral.FrintZVector.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegral.FrintA.data rfl ?_ nil
  direct_walk

def group03 : List Form :=
  part03_0 ++ part03_1 ++ part03_2 ++ part03_3 ++ part03_4 ++ part03_5 ++ part03_6 ++ part03_7

theorem group03_ok : Checked group03 :=
  append (append (append (append (append (append (append (part03_0_ok) part03_1_ok) part03_2_ok) part03_3_ok) part03_4_ok) part03_5_ok) part03_6_ok) part03_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
