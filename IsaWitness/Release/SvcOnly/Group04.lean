/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.DirectList

@[expose] public section
open IsaWitness.Std IsaWitness.Forms.Impl
namespace IsaWitness.Release.Export.SvcOnly.DirectKit
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def part04_0 : List Form :=
  [.frinti_float_aarch64_instrs_float_arithmetic_round_frint,
   .frintm_float_aarch64_instrs_float_arithmetic_round_frint,
   .frintn_float_aarch64_instrs_float_arithmetic_round_frint,
   .frintp_float_aarch64_instrs_float_arithmetic_round_frint,
   .frintx_float_aarch64_instrs_float_arithmetic_round_frint]

private theorem part04_0_ok : Checked part04_0 := by
  refine cons Forms.ScalarFP.ScalarRoundIntegral.FrintI.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegral.FrintM.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegral.FrintN.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegral.FrintP.data rfl ?_ <|
    cons Forms.ScalarFP.ScalarRoundIntegral.FrintX.data rfl ?_ nil
  direct_walk

def part04_1 : List Form :=
  [.frintz_float_aarch64_instrs_float_arithmetic_round_frint,
   .ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert,
   .ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert,
   .ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
   .ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc]

private theorem part04_1_ok : Checked part04_1 := by
  refine cons Forms.ScalarFP.ScalarRoundIntegral.FrintZ.data rfl ?_ <|
    cons Forms.VectorTransfer.InsVector.data rfl ?_ <|
    cons Forms.VectorTransfer.InsGeneral.data rfl ?_ <|
    cons Forms.SimdStructure.Ld1Lane.data rfl ?_ <|
    cons Forms.SimdStructure.Ld1LanePost.data rfl ?_ nil
  direct_walk

def part04_2 : List Form :=
  [.ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb,
   .ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc,
   .ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
   .ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc,
   .ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb]

private theorem part04_2_ok : Checked part04_2 := by
  refine cons Forms.SimdStructure.Ld1Replicate.data rfl ?_ <|
    cons Forms.SimdStructure.Ld1ReplicatePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld2Lane.data rfl ?_ <|
    cons Forms.SimdStructure.Ld2LanePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld2Replicate.data rfl ?_ nil
  direct_walk

def part04_3 : List Form :=
  [.ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc,
   .ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
   .ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc,
   .ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb,
   .ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc]

private theorem part04_3_ok : Checked part04_3 := by
  refine cons Forms.SimdStructure.Ld2ReplicatePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld3Lane.data rfl ?_ <|
    cons Forms.SimdStructure.Ld3LanePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld3Replicate.data rfl ?_ <|
    cons Forms.SimdStructure.Ld3ReplicatePost.data rfl ?_ nil
  direct_walk

def part04_4 : List Form :=
  [.ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
   .ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc,
   .ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb,
   .ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc,
   .st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb]

private theorem part04_4_ok : Checked part04_4 := by
  refine cons Forms.SimdStructure.Ld4Lane.data rfl ?_ <|
    cons Forms.SimdStructure.Ld4LanePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld4Replicate.data rfl ?_ <|
    cons Forms.SimdStructure.Ld4ReplicatePost.data rfl ?_ <|
    cons Forms.SimdStructure.St1Lane.data rfl ?_ nil
  direct_walk

def part04_5 : List Form :=
  [.st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc,
   .st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
   .st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc,
   .st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
   .st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc]

private theorem part04_5_ok : Checked part04_5 := by
  refine cons Forms.SimdStructure.St1LanePost.data rfl ?_ <|
    cons Forms.SimdStructure.St2Lane.data rfl ?_ <|
    cons Forms.SimdStructure.St2LanePost.data rfl ?_ <|
    cons Forms.SimdStructure.St3Lane.data rfl ?_ <|
    cons Forms.SimdStructure.St3LanePost.data rfl ?_ nil
  direct_walk

def part04_6 : List Form :=
  [.st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb,
   .st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc,
   .ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
   .ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
   .ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb]

private theorem part04_6_ok : Checked part04_6 := by
  refine cons Forms.SimdStructure.St4Lane.data rfl ?_ <|
    cons Forms.SimdStructure.St4LanePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld1.data rfl ?_ <|
    cons Forms.SimdStructure.Ld1MultiplePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld2.data rfl ?_ nil
  direct_walk

def part04_7 : List Form :=
  [.ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
   .ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
   .ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc,
   .ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb,
   .ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc]

private theorem part04_7_ok : Checked part04_7 := by
  refine cons Forms.SimdStructure.Ld2MultiplePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld3.data rfl ?_ <|
    cons Forms.SimdStructure.Ld3MultiplePost.data rfl ?_ <|
    cons Forms.SimdStructure.Ld4.data rfl ?_ <|
    cons Forms.SimdStructure.Ld4MultiplePost.data rfl ?_ nil
  direct_walk

def group04 : List Form :=
  part04_0 ++ part04_1 ++ part04_2 ++ part04_3 ++ part04_4 ++ part04_5 ++ part04_6 ++ part04_7

theorem group04_ok : Checked group04 :=
  append (append (append (append (append (append (append (part04_0_ok) part04_1_ok) part04_2_ok) part04_3_ok) part04_4_ok) part04_5_ok) part04_6_ok) part04_7_ok

end IsaWitness.Release.Export.SvcOnly.DirectKit
