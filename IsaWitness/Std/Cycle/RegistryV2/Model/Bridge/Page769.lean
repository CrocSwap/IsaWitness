/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page769 (r : Int) : Option (Key model) :=
  if r < 769 || r > 896 then none
  else
    if r < 833 then
      if r < 801 then
        if r < 785 then
          if r < 777 then
            if r < 773 then
              if r < 771 then
                if r < 770 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd"⟩
              else
                if r < 772 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd"⟩
            else
              if r < 775 then
                if r < 774 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd"⟩
              else
                if r < 776 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd"⟩
          else
            if r < 781 then
              if r < 779 then
                if r < 778 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd"⟩
              else
                if r < 780 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd"⟩
            else
              if r < 783 then
                if r < 782 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_sdiv_aarch64_instrs_integer_arithmetic_div"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_udiv_aarch64_instrs_integer_arithmetic_div"⟩
              else
                if r < 784 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp"⟩
        else
          if r < 793 then
            if r < 789 then
              if r < 787 then
                if r < 786 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp"⟩
              else
                if r < 788 then
                  some ⟨"__DecodeA64_LoadStore", "decode_setp_aarch64_instrs_memory_mcpymset_set"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_setpn_aarch64_instrs_memory_mcpymset_set"⟩
            else
              if r < 791 then
                if r < 790 then
                  some ⟨"__DecodeA64_LoadStore", "decode_setpt_aarch64_instrs_memory_mcpymset_set"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_setptn_aarch64_instrs_memory_mcpymset_set"⟩
              else
                if r < 792 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_setf_aarch64_instrs_integer_flags_setf"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_setgp_aarch64_instrs_memory_mcpymset_setg"⟩
          else
            if r < 797 then
              if r < 795 then
                if r < 794 then
                  some ⟨"__DecodeA64_LoadStore", "decode_setgpn_aarch64_instrs_memory_mcpymset_setg"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_setgpt_aarch64_instrs_memory_mcpymset_setg"⟩
              else
                if r < 796 then
                  some ⟨"__DecodeA64_LoadStore", "decode_setgptn_aarch64_instrs_memory_mcpymset_setg"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose"⟩
            else
              if r < 799 then
                if r < 798 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority"⟩
              else
                if r < 800 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0"⟩
      else
        if r < 817 then
          if r < 809 then
            if r < 805 then
              if r < 803 then
                if r < 802 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash"⟩
              else
                if r < 804 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0"⟩
            else
              if r < 807 then
                if r < 806 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h"⟩
              else
                if r < 808 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0"⟩
          else
            if r < 813 then
              if r < 811 then
                if r < 810 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating"⟩
              else
                if r < 812 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_shl_advsimd_aarch64_instrs_vector_shift_left_sisd"⟩
            else
              if r < 815 then
                if r < 814 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift"⟩
              else
                if r < 816 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int"⟩
        else
          if r < 825 then
            if r < 821 then
              if r < 819 then
                if r < 818 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd"⟩
              else
                if r < 820 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2"⟩
            else
              if r < 823 then
                if r < 822 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a"⟩
              else
                if r < 824 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a"⟩
          else
            if r < 829 then
              if r < 827 then
                if r < 826 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc"⟩
              else
                if r < 828 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64"⟩
            else
              if r < 831 then
                if r < 830 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64"⟩
              else
                if r < 832 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_smax_imm_aarch64_instrs_integer_arithmetic_max_min_smax_imm"⟩
    else
      if r < 865 then
        if r < 849 then
          if r < 841 then
            if r < 837 then
              if r < 835 then
                if r < 834 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single"⟩
              else
                if r < 836 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single"⟩
            else
              if r < 839 then
                if r < 838 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair"⟩
              else
                if r < 840 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair"⟩
          else
            if r < 845 then
              if r < 843 then
                if r < 842 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smaxv_advsimd_aarch64_instrs_vector_reduce_int_max"⟩
              else
                if r < 844 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sminv_advsimd_aarch64_instrs_vector_reduce_int_max"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umaxv_advsimd_aarch64_instrs_vector_reduce_int_max"⟩
            else
              if r < 847 then
                if r < 846 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uminv_advsimd_aarch64_instrs_vector_reduce_int_max"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_smc_aarch64_instrs_system_exceptions_runtime_smc"⟩
              else
                if r < 848 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_smin_imm_aarch64_instrs_integer_arithmetic_max_min_smin_imm"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg"⟩
        else
          if r < 857 then
            if r < 853 then
              if r < 851 then
                if r < 850 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum"⟩
              else
                if r < 852 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum"⟩
            else
              if r < 855 then
                if r < 854 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long"⟩
              else
                if r < 856 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long"⟩
          else
            if r < 861 then
              if r < 859 then
                if r < 858 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla"⟩
              else
                if r < 860 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed"⟩
            else
              if r < 863 then
                if r < 862 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi"⟩
              else
                if r < 864 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product"⟩
      else
        if r < 881 then
          if r < 873 then
            if r < 869 then
              if r < 867 then
                if r < 866 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long"⟩
              else
                if r < 868 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd"⟩
            else
              if r < 871 then
                if r < 870 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd"⟩
              else
                if r < 872 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd"⟩
          else
            if r < 877 then
              if r < 875 then
                if r < 874 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd"⟩
              else
                if r < 876 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd"⟩
            else
              if r < 879 then
                if r < 878 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd"⟩
              else
                if r < 880 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd"⟩
        else
          if r < 889 then
            if r < 885 then
              if r < 883 then
                if r < 882 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd"⟩
              else
                if r < 884 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd"⟩
            else
              if r < 887 then
                if r < 886 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd"⟩
              else
                if r < 888 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd"⟩
          else
            if r < 893 then
              if r < 891 then
                if r < 890 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd"⟩
              else
                if r < 892 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd"⟩
            else
              if r < 895 then
                if r < 894 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd"⟩
              else
                if r < 896 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
