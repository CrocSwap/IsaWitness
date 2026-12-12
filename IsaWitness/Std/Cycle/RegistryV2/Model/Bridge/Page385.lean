/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page385 (r : Int) : Option (Key model) :=
  if r < 385 || r > 512 then none
  else
    if r < 449 then
      if r < 417 then
        if r < 401 then
          if r < 393 then
            if r < 389 then
              if r < 387 then
                if r < 386 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp_sisd"⟩
              else
                if r < 388 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp_simd"⟩
            else
              if r < 391 then
                if r < 390 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp_sisd"⟩
              else
                if r < 392 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_fp_simd"⟩
          else
            if r < 397 then
              if r < 395 then
                if r < 394 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp16_fused"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_fused"⟩
              else
                if r < 396 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp16_fused"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_fused"⟩
            else
              if r < 399 then
                if r < 398 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_mul_norounding_i_lower"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_mul_norounding_i_upper"⟩
              else
                if r < 400 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_mul_norounding_i_lower"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_mul_norounding_i_upper"⟩
        else
          if r < 409 then
            if r < 405 then
              if r < 403 then
                if r < 402 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_mul_norounding_lower"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_mul_norounding_upper"⟩
              else
                if r < 404 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_mul_norounding_lower"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_mul_norounding_upper"⟩
            else
              if r < 407 then
                if r < 406 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmov_advsimd_aarch64_instrs_vector_fp16_movi"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmov_advsimd_aarch64_instrs_vector_logical"⟩
              else
                if r < 408 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmov_float_imm_aarch64_instrs_float_move_fp_imm"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp16_product"⟩
          else
            if r < 413 then
              if r < 411 then
                if r < 410 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_product"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmul_float_aarch64_instrs_float_arithmetic_mul_product"⟩
              else
                if r < 412 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fnmul_float_aarch64_instrs_float_arithmetic_mul_product"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_fp16_sisd"⟩
            else
              if r < 415 then
                if r < 414 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_fp_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_fp16_simd"⟩
              else
                if r < 416 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_fp_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmulx_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_fp16_sisd"⟩
      else
        if r < 433 then
          if r < 425 then
            if r < 421 then
              if r < 419 then
                if r < 418 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmulx_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_fp_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmulx_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_fp16_simd"⟩
              else
                if r < 420 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmulx_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_fp_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmulx_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp16_extended_sisd"⟩
            else
              if r < 423 then
                if r < 422 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmulx_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_extended_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmulx_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp16_extended_simd"⟩
              else
                if r < 424 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fmulx_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_fp_extended_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_fp16_sisd"⟩
          else
            if r < 429 then
              if r < 427 then
                if r < 426 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_float_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_fp16_simd"⟩
              else
                if r < 428 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_float_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecps_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_recps_fp16_sisd"⟩
            else
              if r < 431 then
                if r < 430 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecps_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_recps_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecps_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_recps_fp16_simd"⟩
              else
                if r < 432 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecps_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_recps_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecpx_advsimd_aarch64_instrs_vector_arithmetic_unary_special_frecpx_fp16"⟩
        else
          if r < 441 then
            if r < 437 then
              if r < 435 then
                if r < 434 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frecpx_advsimd_aarch64_instrs_vector_arithmetic_unary_special_frecpx"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64"⟩
              else
                if r < 436 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64"⟩
            else
              if r < 439 then
                if r < 438 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64"⟩
              else
                if r < 440 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64"⟩
          else
            if r < 445 then
              if r < 443 then
                if r < 442 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round"⟩
              else
                if r < 444 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round"⟩
            else
              if r < 447 then
                if r < 446 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round"⟩
              else
                if r < 448 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round"⟩
    else
      if r < 481 then
        if r < 465 then
          if r < 457 then
            if r < 453 then
              if r < 451 then
                if r < 450 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round"⟩
              else
                if r < 452 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round"⟩
            else
              if r < 455 then
                if r < 454 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round"⟩
              else
                if r < 456 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frinta_float_aarch64_instrs_float_arithmetic_round_frint"⟩
          else
            if r < 461 then
              if r < 459 then
                if r < 458 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frinti_float_aarch64_instrs_float_arithmetic_round_frint"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintm_float_aarch64_instrs_float_arithmetic_round_frint"⟩
              else
                if r < 460 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintn_float_aarch64_instrs_float_arithmetic_round_frint"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintp_float_aarch64_instrs_float_arithmetic_round_frint"⟩
            else
              if r < 463 then
                if r < 462 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintx_float_aarch64_instrs_float_arithmetic_round_frint"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frintz_float_aarch64_instrs_float_arithmetic_round_frint"⟩
              else
                if r < 464 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frsqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frsqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_float_sisd"⟩
        else
          if r < 473 then
            if r < 469 then
              if r < 467 then
                if r < 466 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frsqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frsqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_float_simd"⟩
              else
                if r < 468 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frsqrts_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_rsqrts_fp16_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frsqrts_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_rsqrts_sisd"⟩
            else
              if r < 471 then
                if r < 470 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frsqrts_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_rsqrts_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_frsqrts_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_rsqrts_simd"⟩
              else
                if r < 472 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fsqrt_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_fp16"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fsqrt_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt"⟩
          else
            if r < 477 then
              if r < 475 then
                if r < 474 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp16_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_fsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_fp_simd"⟩
              else
                if r < 476 then
                  some ⟨"__DecodeA64_LoadStore", "decode_gcsstr_aarch64_instrs_memory_gcs_general_register"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_gcssttr_aarch64_instrs_memory_gcs_general_register"⟩
            else
              if r < 479 then
                if r < 478 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_gmi_aarch64_instrs_integer_tags_mcinserttagmask"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_hlt_aarch64_instrs_system_exceptions_debug_halt"⟩
              else
                if r < 480 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_hvc_aarch64_instrs_system_exceptions_runtime_hvc"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert"⟩
      else
        if r < 497 then
          if r < 489 then
            if r < 485 then
              if r < 483 then
                if r < 482 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_irg_aarch64_instrs_integer_tags_mcinsertrandomtag"⟩
              else
                if r < 484 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_isb_aarch64_instrs_system_barriers_isb"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb"⟩
            else
              if r < 487 then
                if r < 486 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb"⟩
              else
                if r < 488 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb"⟩
          else
            if r < 493 then
              if r < 491 then
                if r < 490 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb"⟩
              else
                if r < 492 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb"⟩
            else
              if r < 495 then
                if r < 494 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb"⟩
              else
                if r < 496 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb"⟩
        else
          if r < 505 then
            if r < 501 then
              if r < 499 then
                if r < 498 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb"⟩
              else
                if r < 500 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb"⟩
            else
              if r < 503 then
                if r < 502 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb"⟩
              else
                if r < 504 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb"⟩
          else
            if r < 509 then
              if r < 507 then
                if r < 506 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb"⟩
              else
                if r < 508 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb"⟩
            else
              if r < 511 then
                if r < 510 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb"⟩
              else
                if r < 512 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
