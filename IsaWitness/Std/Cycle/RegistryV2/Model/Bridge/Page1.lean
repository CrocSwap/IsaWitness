/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page1 (r : Int) : Option (Key model) :=
  if r < 1 || r > 128 then none
  else
    if r < 65 then
      if r < 33 then
        if r < 17 then
          if r < 9 then
            if r < 5 then
              if r < 3 then
                if r < 2 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_abs_aarch64_instrs_integer_arithmetic_unary_abs"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd"⟩
              else
                if r < 4 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd"⟩
            else
              if r < 7 then
                if r < 6 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry"⟩
              else
                if r < 8 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_adcs_aarch64_instrs_integer_arithmetic_add_sub_carry"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_sbc_aarch64_instrs_integer_arithmetic_add_sub_carry"⟩
          else
            if r < 13 then
              if r < 11 then
                if r < 10 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd"⟩
              else
                if r < 12 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd"⟩
            else
              if r < 15 then
                if r < 14 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg"⟩
              else
                if r < 16 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg"⟩
        else
          if r < 25 then
            if r < 21 then
              if r < 19 then
                if r < 18 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate"⟩
              else
                if r < 20 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate"⟩
            else
              if r < 23 then
                if r < 22 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg"⟩
              else
                if r < 24 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg"⟩
          else
            if r < 29 then
              if r < 27 then
                if r < 26 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_addg_aarch64_instrs_integer_tags_mcaddtag"⟩
              else
                if r < 28 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow"⟩
            else
              if r < 31 then
                if r < 30 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow"⟩
              else
                if r < 32 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd"⟩
      else
        if r < 49 then
          if r < 41 then
            if r < 37 then
              if r < 35 then
                if r < 34 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_addv_advsimd_aarch64_instrs_vector_reduce_add_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_adr_aarch64_instrs_integer_arithmetic_address_pc_rel"⟩
              else
                if r < 36 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_adrp_aarch64_instrs_integer_arithmetic_address_pc_rel"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_aesd_advsimd_aarch64_instrs_vector_crypto_aes_round"⟩
            else
              if r < 39 then
                if r < 38 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_aese_advsimd_aarch64_instrs_vector_crypto_aes_round"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix"⟩
              else
                if r < 40 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_and_log_imm_aarch64_instrs_integer_logical_immediate"⟩
          else
            if r < 45 then
              if r < 43 then
                if r < 42 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_ands_log_imm_aarch64_instrs_integer_logical_immediate"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_eor_log_imm_aarch64_instrs_integer_logical_immediate"⟩
              else
                if r < 44 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_orr_log_imm_aarch64_instrs_integer_logical_immediate"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr"⟩
            else
              if r < 47 then
                if r < 46 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr"⟩
              else
                if r < 48 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg"⟩
        else
          if r < 57 then
            if r < 53 then
              if r < 51 then
                if r < 50 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_ands_log_shift_aarch64_instrs_integer_logical_shiftedreg"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_bic_log_shift_aarch64_instrs_integer_logical_shiftedreg"⟩
              else
                if r < 52 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_bics_aarch64_instrs_integer_logical_shiftedreg"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_eon_aarch64_instrs_integer_logical_shiftedreg"⟩
            else
              if r < 55 then
                if r < 54 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_eor_log_shift_aarch64_instrs_integer_logical_shiftedreg"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_orn_log_shift_aarch64_instrs_integer_logical_shiftedreg"⟩
              else
                if r < 56 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_orr_log_shift_aarch64_instrs_integer_logical_shiftedreg"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_asrv_aarch64_instrs_integer_shift_variable"⟩
          else
            if r < 61 then
              if r < 59 then
                if r < 58 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_lslv_aarch64_instrs_integer_shift_variable"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_lsrv_aarch64_instrs_integer_shift_variable"⟩
              else
                if r < 60 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_rorv_aarch64_instrs_integer_shift_variable"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_autda_aarch64_instrs_integer_pac_autda_dp_1src"⟩
            else
              if r < 63 then
                if r < 62 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_autdb_aarch64_instrs_integer_pac_autdb_dp_1src"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_autia_aarch64_instrs_integer_pac_autia_dp_1src"⟩
              else
                if r < 64 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_autia_aarch64_instrs_integer_pac_autia_hint"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_autib_aarch64_instrs_integer_pac_autib_dp_1src"⟩
    else
      if r < 97 then
        if r < 81 then
          if r < 73 then
            if r < 69 then
              if r < 67 then
                if r < 66 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_autib_aarch64_instrs_integer_pac_autib_hint"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_axflag_aarch64_instrs_integer_flags_axflag"⟩
              else
                if r < 68 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_b_uncond_aarch64_instrs_branch_unconditional_immediate"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_bl_aarch64_instrs_branch_unconditional_immediate"⟩
            else
              if r < 71 then
                if r < 70 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_b_cond_aarch64_instrs_branch_conditional_cond"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_bc_cond_aarch64_instrs_branch_conditional_hinted"⟩
              else
                if r < 72 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bfcvt_float_aarch64_instrs_vector_cvt_bf16_scalar"⟩
          else
            if r < 77 then
              if r < 75 then
                if r < 74 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bfcvtn_advsimd_aarch64_instrs_vector_cvt_bf16_vector"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bfdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_bfdot"⟩
              else
                if r < 76 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bfdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_bfdot"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_bfm_aarch64_instrs_integer_bitfield"⟩
            else
              if r < 79 then
                if r < 78 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_sbfm_aarch64_instrs_integer_bitfield"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_ubfm_aarch64_instrs_integer_bitfield"⟩
              else
                if r < 80 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bfmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_bf16_long"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bfmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_acc_bf16_long"⟩
        else
          if r < 89 then
            if r < 85 then
              if r < 83 then
                if r < 82 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bfmmla_advsimd_aarch64_instrs_vector_bfmmla"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bic_advsimd_imm_aarch64_instrs_vector_logical"⟩
              else
                if r < 84 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_movi_advsimd_aarch64_instrs_vector_logical"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_mvni_advsimd_aarch64_instrs_vector_logical"⟩
            else
              if r < 87 then
                if r < 86 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_orr_advsimd_imm_aarch64_instrs_vector_logical"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor"⟩
              else
                if r < 88 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor"⟩
          else
            if r < 93 then
              if r < 91 then
                if r < 90 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_blr_aarch64_instrs_branch_unconditional_register"⟩
              else
                if r < 92 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_blra_aarch64_instrs_branch_unconditional_register"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_br_aarch64_instrs_branch_unconditional_register"⟩
            else
              if r < 95 then
                if r < 94 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_bra_aarch64_instrs_branch_unconditional_register"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_ret_aarch64_instrs_branch_unconditional_register"⟩
              else
                if r < 96 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_reta_aarch64_instrs_branch_unconditional_register"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_brk_aarch64_instrs_system_exceptions_debug_breakpoint"⟩
      else
        if r < 113 then
          if r < 105 then
            if r < 101 then
              if r < 99 then
                if r < 98 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_bti_aarch64_instrs_system_hints"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_chkfeat_aarch64_instrs_system_hints"⟩
              else
                if r < 100 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_clrbhb_aarch64_instrs_system_hints"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_csdb_aarch64_instrs_system_hints"⟩
            else
              if r < 103 then
                if r < 102 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_dgh_aarch64_instrs_system_hints"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_esb_aarch64_instrs_system_hints"⟩
              else
                if r < 104 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_gcsb_aarch64_instrs_system_hints"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_hint_aarch64_instrs_system_hints"⟩
          else
            if r < 109 then
              if r < 107 then
                if r < 106 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_nop_aarch64_instrs_system_hints"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_psb_aarch64_instrs_system_hints"⟩
              else
                if r < 108 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_sev_aarch64_instrs_system_hints"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_sevl_aarch64_instrs_system_hints"⟩
            else
              if r < 111 then
                if r < 110 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_tsb_aarch64_instrs_system_hints"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_wfe_aarch64_instrs_system_hints"⟩
              else
                if r < 112 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_wfi_aarch64_instrs_system_hints"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_yield_aarch64_instrs_system_hints"⟩
        else
          if r < 121 then
            if r < 117 then
              if r < 115 then
                if r < 114 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cas_aarch64_instrs_memory_atomicops_cas_single"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_casb_aarch64_instrs_memory_atomicops_cas_single"⟩
              else
                if r < 116 then
                  some ⟨"__DecodeA64_LoadStore", "decode_cash_aarch64_instrs_memory_atomicops_cas_single"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_casp_aarch64_instrs_memory_atomicops_cas_pair"⟩
            else
              if r < 119 then
                if r < 118 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_cbnz_aarch64_instrs_branch_conditional_compare"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_cbz_aarch64_instrs_branch_conditional_compare"⟩
              else
                if r < 120 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_ccmn_reg_aarch64_instrs_integer_conditional_compare_register"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_ccmp_reg_aarch64_instrs_integer_conditional_compare_register"⟩
          else
            if r < 125 then
              if r < 123 then
                if r < 122 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate"⟩
              else
                if r < 124 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_cfinv_aarch64_instrs_integer_flags_cfinv"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_clrex_aarch64_instrs_system_monitors"⟩
            else
              if r < 127 then
                if r < 126 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz"⟩
              else
                if r < 128 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_cls_int_aarch64_instrs_integer_arithmetic_cnt"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_clz_int_aarch64_instrs_integer_arithmetic_cnt"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
