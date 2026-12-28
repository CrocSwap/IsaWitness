/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part06_0 : List Form :=
  [.ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long,
   .uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long,
   .usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long,
   .saddlv_advsimd_aarch64_instrs_vector_reduce_add_long,
   .uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long]

private theorem part06_0_ok : Checked part06_0 := by
  refine cons Forms.VectorArithmetic.Ssubl.data rfl ?_ <|
    cons Forms.VectorArithmetic.Uaddl.data rfl ?_ <|
    cons Forms.VectorArithmetic.Usubl.data rfl ?_ <|
    cons Forms.VectorArithmetic.Saddlv.data rfl ?_ <|
    cons Forms.VectorArithmetic.Uaddlv.data rfl ?_ nil
  direct_walk

def part06_1 : List Form :=
  [.saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide,
   .ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide,
   .uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide,
   .usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide,
   .scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd]

private theorem part06_1_ok : Checked part06_1 := by
  refine cons Forms.VectorArithmetic.Saddw.data rfl ?_ <|
    cons Forms.VectorArithmetic.Ssubw.data rfl ?_ <|
    cons Forms.VectorArithmetic.Uaddw.data rfl ?_ <|
    cons Forms.VectorArithmetic.Usubw.data rfl ?_ <|
    cons Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.data rfl ?_ nil
  direct_walk

def part06_2 : List Form :=
  [.scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd,
   .ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd,
   .ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd,
   .scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd,
   .scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd]

private theorem part06_2_ok : Checked part06_2 := by
  refine cons Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.data rfl ?_ <|
    cons Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.data rfl ?_ <|
    cons Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.data rfl ?_ <|
    cons Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.data rfl ?_ nil
  direct_walk

def part06_3 : List Form :=
  [.scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd,
   .scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd,
   .ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd,
   .ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd,
   .ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd]

private theorem part06_3_ok : Checked part06_3 := by
  refine cons Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.data rfl ?_ <|
    cons Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.data rfl ?_ <|
    cons Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.data rfl ?_ <|
    cons Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.data rfl ?_ nil
  direct_walk

def part06_4 : List Form :=
  [.ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd,
   .sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp,
   .udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp,
   .sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp,
   .udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp]

private theorem part06_4_ok : Checked part06_4 := by
  refine cons Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.data rfl ?_ <|
    cons Forms.VectorArithmetic.SdotVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.UdotVector.data rfl ?_ <|
    cons Forms.VectorArithmetic.SdotElement.data rfl ?_ <|
    cons Forms.VectorArithmetic.UdotElement.data rfl ?_ nil
  direct_walk

def part06_5 : List Form :=
  [.sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose,
   .sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash,
   .sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority,
   .sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity,
   .sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0]

private theorem part06_5_ok : Checked part06_5 := by
  refine cons Forms.Crypto.SHA1C.data rfl ?_ <|
    cons Forms.Crypto.SHA1H.data rfl ?_ <|
    cons Forms.Crypto.SHA1M.data rfl ?_ <|
    cons Forms.Crypto.SHA1P.data rfl ?_ <|
    cons Forms.Crypto.SHA1SU0.data rfl ?_ nil
  direct_walk

def part06_6 : List Form :=
  [.sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1,
   .sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash,
   .sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash,
   .sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0,
   .sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1]

private theorem part06_6_ok : Checked part06_6 := by
  refine cons Forms.Crypto.SHA1SU1.data rfl ?_ <|
    cons Forms.Crypto.SHA256H.data rfl ?_ <|
    cons Forms.Crypto.SHA256H2.data rfl ?_ <|
    cons Forms.Crypto.SHA256SU0.data rfl ?_ <|
    cons Forms.Crypto.SHA256SU1.data rfl ?_ nil
  direct_walk

def part06_7 : List Form :=
  [.sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h,
   .sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2,
   .sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0,
   .sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1,
   .shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating]

private theorem part06_7_ok : Checked part06_7 := by
  refine cons Forms.Crypto.SHA512H.data rfl ?_ <|
    cons Forms.Crypto.SHA512H2.data rfl ?_ <|
    cons Forms.Crypto.SHA512SU0.data rfl ?_ <|
    cons Forms.Crypto.SHA512SU1.data rfl ?_ <|
    cons Forms.VectorArithmetic.ShaddVector.data rfl ?_ nil
  direct_walk

def group06 : List Form :=
  part06_0 ++ part06_1 ++ part06_2 ++ part06_3 ++ part06_4 ++ part06_5 ++ part06_6 ++ part06_7

theorem group06_ok : Checked group06 :=
  append (append (append (append (append (append (append (part06_0_ok) part06_1_ok) part06_2_ok) part06_3_ok) part06_4_ok) part06_5_ok) part06_6_ok) part06_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
