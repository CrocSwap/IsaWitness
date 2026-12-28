/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part02_0 : List Form :=
  [.fcvtmu_float_aarch64_instrs_float_convert_int,
   .fcvtns_float_aarch64_instrs_float_convert_int,
   .fcvtnu_float_aarch64_instrs_float_convert_int,
   .fcvtps_float_aarch64_instrs_float_convert_int,
   .fcvtpu_float_aarch64_instrs_float_convert_int]

private theorem part02_0_ok : Checked part02_0 := by
  refine cons Forms.ScalarFP.Fcvtmu.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtns.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtnu.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtps.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtpu.data rfl ?_ nil
  direct_walk

def part02_1 : List Form :=
  [.fcvtzs_float_int_aarch64_instrs_float_convert_int,
   .fcvtzu_float_int_aarch64_instrs_float_convert_int,
   .fjcvtzs_aarch64_instrs_float_convert_int,
   .fmov_float_gen_aarch64_instrs_float_convert_int,
   .scvtf_float_int_aarch64_instrs_float_convert_int]

private theorem part02_1_ok : Checked part02_1 := by
  refine cons Forms.ScalarFP.Fcvtzs.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtzu.data rfl ?_ <|
    cons Forms.ScalarFP.Fjcvtzs.data rfl ?_ <|
    cons Forms.ScalarFP.FmovGen.data rfl ?_ <|
    cons Forms.ScalarFP.Scvtf.data rfl ?_ nil
  direct_walk

def part02_2 : List Form :=
  [.ucvtf_float_int_aarch64_instrs_float_convert_int,
   .fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen,
   .fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd,
   .fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
   .fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd]

private theorem part02_2_ok : Checked part02_2 := by
  refine cons Forms.ScalarFP.Ucvtf.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtl.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtmsHalfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtmsFullScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtmsHalfVector.data rfl ?_ nil
  direct_walk

def part02_3 : List Form :=
  [.fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd,
   .fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd,
   .fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
   .fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd,
   .fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd]

private theorem part02_3_ok : Checked part02_3 := by
  refine cons Forms.ScalarFP.FcvtmsFullVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtmuHalfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtmuFullScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtmuHalfVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtmuFullVector.data rfl ?_ nil
  direct_walk

def part02_4 : List Form :=
  [.fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd,
   .fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
   .fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd,
   .fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd,
   .fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd]

private theorem part02_4_ok : Checked part02_4 := by
  refine cons Forms.ScalarFP.FcvtnsHalfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtnsFullScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtnsHalfVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtnsFullVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtnuHalfScalar.data rfl ?_ nil
  direct_walk

def part02_5 : List Form :=
  [.fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
   .fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd,
   .fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd,
   .fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd,
   .fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd]

private theorem part02_5_ok : Checked part02_5 := by
  refine cons Forms.ScalarFP.FcvtnuFullScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtnuHalfVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtnuFullVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtpsHalfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtpsFullScalar.data rfl ?_ nil
  direct_walk

def part02_6 : List Form :=
  [.fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd,
   .fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd,
   .fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd,
   .fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
   .fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd]

private theorem part02_6_ok : Checked part02_6 := by
  refine cons Forms.ScalarFP.FcvtpsHalfVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtpsFullVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtpuHalfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtpuFullScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtpuHalfVector.data rfl ?_ nil
  direct_walk

def part02_7 : List Form :=
  [.fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd,
   .fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd,
   .fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
   .fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd,
   .fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd]

private theorem part02_7_ok : Checked part02_7 := by
  refine cons Forms.ScalarFP.FcvtpuFullVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtzsHalfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtzsFullScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtzsHalfVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtzsFullVector.data rfl ?_ nil
  direct_walk

def group02 : List Form :=
  part02_0 ++ part02_1 ++ part02_2 ++ part02_3 ++ part02_4 ++ part02_5 ++ part02_6 ++ part02_7

theorem group02_ok : Checked group02 :=
  append (append (append (append (append (append (append (part02_0_ok) part02_1_ok) part02_2_ok) part02_3_ok) part02_4_ok) part02_5_ok) part02_6_ok) part02_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
