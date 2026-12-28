/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part11_0 : List Form :=
  [.uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip,
   .uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip,
   .xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar,
   .xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat,
   .zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip]

private theorem part11_0_ok : Checked part11_0 := by
  refine cons Forms.VectorPermute.Uzp1.data rfl ?_ <|
    cons Forms.VectorPermute.Uzp2.data rfl ?_ <|
    cons Forms.Crypto.XAR.data rfl ?_ <|
    cons Forms.VectorArithmetic.Xtn.data rfl ?_ <|
    cons Forms.VectorPermute.Zip1.data rfl ?_ nil
  direct_walk

def part11_1 : List Form :=
  [.zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip,
   .smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
   .ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
   .usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla,
   .usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot]

private theorem part11_1_ok : Checked part11_1 := by
  refine cons Forms.VectorPermute.Zip2.data rfl ?_ <|
    cons Forms.VectorArithmetic.Smmla.data rfl ?_ <|
    cons Forms.VectorArithmetic.Ummla.data rfl ?_ <|
    cons Forms.VectorArithmetic.Usmmla.data rfl ?_ <|
    cons Forms.VectorArithmetic.UsdotVector.data rfl ?_ nil
  direct_walk

def part11_2 : List Form :=
  [.CNTD_R_S__,
   .fadd_float_aarch64_instrs_float_arithmetic_add_sub,
   .fdiv_float_aarch64_instrs_float_arithmetic_div,
   .fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub,
   .fmax_float_aarch64_instrs_float_arithmetic_max_min]

private theorem part11_2_ok : Checked part11_2 := by
  refine cons Forms.Sve.Cntd.data rfl ?_ <|
    cons Forms.ScalarFP.Fadd.data rfl ?_ <|
    cons Forms.ScalarFP.Fdiv.data rfl ?_ <|
    cons Forms.ScalarFP.Fmadd.data rfl ?_ <|
    cons Forms.ScalarFP.MinMax.Fmax.data rfl ?_ nil
  direct_walk

def part11_3 : List Form :=
  [.fmaxnm_float_aarch64_instrs_float_arithmetic_max_min,
   .fmin_float_aarch64_instrs_float_arithmetic_max_min,
   .fminnm_float_aarch64_instrs_float_arithmetic_max_min,
   .fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub,
   .fmul_float_aarch64_instrs_float_arithmetic_mul_product]

private theorem part11_3_ok : Checked part11_3 := by
  refine cons Forms.ScalarFP.MinMax.Fmaxnm.data rfl ?_ <|
    cons Forms.ScalarFP.MinMax.Fmin.data rfl ?_ <|
    cons Forms.ScalarFP.MinMax.Fminnm.data rfl ?_ <|
    cons Forms.ScalarFP.NegatedArithmetic.Fmsub.data rfl ?_ <|
    cons Forms.ScalarFP.Fmul.data rfl ?_ nil
  direct_walk

def part11_4 : List Form :=
  [.fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub,
   .fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub,
   .fnmul_float_aarch64_instrs_float_arithmetic_mul_product,
   .fsub_float_aarch64_instrs_float_arithmetic_add_sub]

private theorem part11_4_ok : Checked part11_4 := by
  refine cons Forms.ScalarFP.NegatedArithmetic.Fnmadd.data rfl ?_ <|
    cons Forms.ScalarFP.NegatedArithmetic.Fnmsub.data rfl ?_ <|
    cons Forms.ScalarFP.NegatedArithmetic.Fnmul.data rfl ?_ <|
    cons Forms.ScalarFP.Fsub.data rfl ?_ nil
  direct_walk

def group11 : List Form :=
  part11_0 ++ part11_1 ++ part11_2 ++ part11_3 ++ part11_4

theorem group11_ok : Checked group11 :=
  append (append (append (append (part11_0_ok) part11_1_ok) part11_2_ok) part11_3_ok) part11_4_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
