/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part01_0 : List Form :=
  [.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd,
   .cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd,
   .cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd,
   .cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd,
   .cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd]

private theorem part01_0_ok : Checked part01_0 := by
  refine cons Forms.VectorArithmetic.CmleZeroScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmleZero.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmeqRegScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmeqReg.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmtstScalar.data rfl ?_ nil
  direct_walk

def part01_1 : List Form :=
  [.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd,
   .cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd,
   .cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd,
   .cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd,
   .cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd]

private theorem part01_1_ok : Checked part01_1 := by
  refine cons Forms.VectorArithmetic.Cmtst.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmgeRegScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmgeReg.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmgtRegScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmgtReg.data rfl ?_ nil
  direct_walk

def part01_2 : List Form :=
  [.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd,
   .cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd,
   .cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd,
   .cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd,
   .cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd]

private theorem part01_2_ok : Checked part01_2 := by
  refine cons Forms.VectorArithmetic.CmhiScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.Cmhi.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmhsScalar.data rfl ?_ <|
    cons Forms.VectorArithmetic.Cmhs.data rfl ?_ <|
    cons Forms.VectorArithmetic.CmltZeroScalar.data rfl ?_ nil
  direct_walk

def part01_3 : List Form :=
  [.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd,
   .cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt,
   .dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd,
   .dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd,
   .dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup]

private theorem part01_3_ok : Checked part01_3 := by
  refine cons Forms.VectorArithmetic.CmltZero.data rfl ?_ <|
    cons Forms.VectorArithmetic.Cnt.data rfl ?_ <|
    cons Forms.VectorTransfer.DupScalar.data rfl ?_ <|
    cons Forms.VectorTransfer.DupVector.data rfl ?_ <|
    cons Forms.VectorTransfer.DupGeneral.data rfl ?_ nil
  direct_walk

def part01_4 : List Form :=
  [.eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3,
   .ext_advsimd_aarch64_instrs_vector_transfer_vector_extract,
   .fabs_float_aarch64_instrs_float_arithmetic_unary,
   .fneg_float_aarch64_instrs_float_arithmetic_unary,
   .fccmp_float_aarch64_instrs_float_compare_cond]

private theorem part01_4_ok : Checked part01_4 := by
  refine cons Forms.Crypto.EOR3.data rfl ?_ <|
    cons Forms.VectorPermute.Ext.data rfl ?_ <|
    cons Forms.ScalarFP.Fabs.data rfl ?_ <|
    cons Forms.ScalarFP.Fneg.data rfl ?_ <|
    cons Forms.ScalarFP.Fccmp.data rfl ?_ nil
  direct_walk

def part01_5 : List Form :=
  [.fccmpe_float_aarch64_instrs_float_compare_cond,
   .fcmp_float_aarch64_instrs_float_compare_uncond,
   .fcmpe_float_aarch64_instrs_float_compare_uncond,
   .fcvt_float_aarch64_instrs_float_convert_fp,
   .fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd]

private theorem part01_5_ok : Checked part01_5 := by
  refine cons Forms.ScalarFP.Fccmpe.data rfl ?_ <|
    cons Forms.ScalarFP.Fcmp.data rfl ?_ <|
    cons Forms.ScalarFP.Fcmpe.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvt.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtasHalfScalar.data rfl ?_ nil
  direct_walk

def part01_6 : List Form :=
  [.fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd,
   .fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd,
   .fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd,
   .fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd,
   .fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd]

private theorem part01_6_ok : Checked part01_6 := by
  refine cons Forms.ScalarFP.FcvtasFullScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtasHalfVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtasFullVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtauHalfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtauFullScalar.data rfl ?_ nil
  direct_walk

def part01_7 : List Form :=
  [.fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd,
   .fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd,
   .fcvtas_float_aarch64_instrs_float_convert_int,
   .fcvtau_float_aarch64_instrs_float_convert_int,
   .fcvtms_float_aarch64_instrs_float_convert_int]

private theorem part01_7_ok : Checked part01_7 := by
  refine cons Forms.ScalarFP.FcvtauHalfVector.data rfl ?_ <|
    cons Forms.ScalarFP.FcvtauFullVector.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtas.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtau.data rfl ?_ <|
    cons Forms.ScalarFP.Fcvtms.data rfl ?_ nil
  direct_walk

def group01 : List Form :=
  part01_0 ++ part01_1 ++ part01_2 ++ part01_3 ++ part01_4 ++ part01_5 ++ part01_6 ++ part01_7

theorem group01_ok : Checked group01 :=
  append (append (append (append (append (append (append (part01_0_ok) part01_1_ok) part01_2_ok) part01_3_ok) part01_4_ok) part01_5_ok) part01_6_ok) part01_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
