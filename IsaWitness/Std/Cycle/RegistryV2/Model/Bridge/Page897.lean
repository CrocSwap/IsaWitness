/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page897 (r : Int) : Option (Key model) :=
  if r < 897 || r > 1024 then none
  else
    if r < 961 then
      if r < 929 then
        if r < 913 then
          if r < 905 then
            if r < 901 then
              if r < 899 then
                if r < 898 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd"⟩
              else
                if r < 900 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd"⟩
            else
              if r < 903 then
                if r < 902 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd"⟩
              else
                if r < 904 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd"⟩
          else
            if r < 909 then
              if r < 907 then
                if r < 906 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd"⟩
              else
                if r < 908 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd"⟩
            else
              if r < 911 then
                if r < 910 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd"⟩
              else
                if r < 912 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd"⟩
        else
          if r < 921 then
            if r < 917 then
              if r < 915 then
                if r < 914 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd"⟩
              else
                if r < 916 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd"⟩
            else
              if r < 919 then
                if r < 918 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd"⟩
              else
                if r < 920 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd"⟩
          else
            if r < 925 then
              if r < 923 then
                if r < 922 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd"⟩
              else
                if r < 924 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd"⟩
            else
              if r < 927 then
                if r < 926 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd"⟩
              else
                if r < 928 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd"⟩
      else
        if r < 945 then
          if r < 937 then
            if r < 933 then
              if r < 931 then
                if r < 930 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd"⟩
              else
                if r < 932 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd"⟩
            else
              if r < 935 then
                if r < 934 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd"⟩
              else
                if r < 936 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd"⟩
          else
            if r < 941 then
              if r < 939 then
                if r < 938 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd"⟩
              else
                if r < 940 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd"⟩
            else
              if r < 943 then
                if r < 942 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd"⟩
              else
                if r < 944 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd"⟩
        else
          if r < 953 then
            if r < 949 then
              if r < 947 then
                if r < 946 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd"⟩
              else
                if r < 948 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding"⟩
            else
              if r < 951 then
                if r < 950 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd"⟩
              else
                if r < 952 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_srshr_advsimd_aarch64_instrs_vector_shift_right_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_srshr_advsimd_aarch64_instrs_vector_shift_right_simd"⟩
          else
            if r < 957 then
              if r < 955 then
                if r < 954 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_srsra_advsimd_aarch64_instrs_vector_shift_right_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_srsra_advsimd_aarch64_instrs_vector_shift_right_simd"⟩
              else
                if r < 956 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sshr_advsimd_aarch64_instrs_vector_shift_right_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sshr_advsimd_aarch64_instrs_vector_shift_right_simd"⟩
            else
              if r < 959 then
                if r < 958 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ssra_advsimd_aarch64_instrs_vector_shift_right_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ssra_advsimd_aarch64_instrs_vector_shift_right_simd"⟩
              else
                if r < 960 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_urshr_advsimd_aarch64_instrs_vector_shift_right_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_urshr_advsimd_aarch64_instrs_vector_shift_right_simd"⟩
    else
      if r < 993 then
        if r < 977 then
          if r < 969 then
            if r < 965 then
              if r < 963 then
                if r < 962 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ursra_advsimd_aarch64_instrs_vector_shift_right_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ursra_advsimd_aarch64_instrs_vector_shift_right_simd"⟩
              else
                if r < 964 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ushr_advsimd_aarch64_instrs_vector_shift_right_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ushr_advsimd_aarch64_instrs_vector_shift_right_simd"⟩
            else
              if r < 967 then
                if r < 966 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usra_advsimd_aarch64_instrs_vector_shift_right_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usra_advsimd_aarch64_instrs_vector_shift_right_simd"⟩
              else
                if r < 968 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sshll_advsimd_aarch64_instrs_vector_shift_left_long"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ushll_advsimd_aarch64_instrs_vector_shift_left_long"⟩
          else
            if r < 973 then
              if r < 971 then
                if r < 970 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st2g_aarch64_instrs_integer_tags_mcsettagpairpost"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st2g_aarch64_instrs_integer_tags_mcsettagpairpre"⟩
              else
                if r < 972 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st2g_aarch64_instrs_integer_tags_mcsettagpair"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st64b_aarch64_instrs_memory_atomicops_st_acc_st64b"⟩
            else
              if r < 975 then
                if r < 974 then
                  some ⟨"__DecodeA64_LoadStore", "decode_st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0"⟩
              else
                if r < 976 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stg_aarch64_instrs_integer_tags_mcsettagpost"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stg_aarch64_instrs_integer_tags_mcsettagpre"⟩
        else
          if r < 985 then
            if r < 981 then
              if r < 979 then
                if r < 978 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stg_aarch64_instrs_integer_tags_mcsettag"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stgm_aarch64_instrs_integer_tags_mcsettagarray"⟩
              else
                if r < 980 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapairpost"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapairpre"⟩
            else
              if r < 983 then
                if r < 982 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapair"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stilp_aarch64_instrs_memory_ordered_pair_stilp"⟩
              else
                if r < 984 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stz2g_aarch64_instrs_integer_tags_mcsettagpairandzerodatapost"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stz2g_aarch64_instrs_integer_tags_mcsettagpairandzerodatapre"⟩
          else
            if r < 989 then
              if r < 987 then
                if r < 986 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stz2g_aarch64_instrs_integer_tags_mcsettagpairandzerodata"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stzg_aarch64_instrs_integer_tags_mcsettagandzerodatapost"⟩
              else
                if r < 988 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stzg_aarch64_instrs_integer_tags_mcsettagandzerodatapre"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_stzg_aarch64_instrs_integer_tags_mcsettagandzerodata"⟩
            else
              if r < 991 then
                if r < 990 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stzgm_aarch64_instrs_integer_tags_mcsettagandzeroarray"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_subg_aarch64_instrs_integer_tags_mcsubtag"⟩
              else
                if r < 992 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags"⟩
      else
        if r < 1009 then
          if r < 1001 then
            if r < 997 then
              if r < 995 then
                if r < 994 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp"⟩
              else
                if r < 996 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd"⟩
            else
              if r < 999 then
                if r < 998 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd"⟩
              else
                if r < 1000 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_svc_aarch64_instrs_system_exceptions_runtime_svc"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_swp_aarch64_instrs_memory_atomicops_swp"⟩
          else
            if r < 1005 then
              if r < 1003 then
                if r < 1002 then
                  some ⟨"__DecodeA64_LoadStore", "decode_swpb_aarch64_instrs_memory_atomicops_swp"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_swph_aarch64_instrs_memory_atomicops_swp"⟩
              else
                if r < 1004 then
                  some ⟨"__DecodeA64_LoadStore", "decode_swpp_aarch64_instrs_memory_atomicops_swp_128"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_sys_aarch64_instrs_system_sysops"⟩
            else
              if r < 1007 then
                if r < 1006 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_sysl_aarch64_instrs_system_sysops"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_sysp_aarch64_instrs_system_sysops_128"⟩
              else
                if r < 1008 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_tbx_advsimd_aarch64_instrs_vector_transfer_vector_table"⟩
        else
          if r < 1017 then
            if r < 1013 then
              if r < 1011 then
                if r < 1010 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_tbnz_aarch64_instrs_branch_conditional_test"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_tbz_aarch64_instrs_branch_conditional_test"⟩
              else
                if r < 1012 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_tcancel_aarch64_instrs_system_tme_tcancel"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_tcommit_aarch64_instrs_system_tme_tcommit"⟩
            else
              if r < 1015 then
                if r < 1014 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose"⟩
              else
                if r < 1016 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_tstart_aarch64_instrs_system_tme_tstart"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_ttest_aarch64_instrs_system_tme_ttest"⟩
          else
            if r < 1021 then
              if r < 1019 then
                if r < 1018 then
                  some ⟨"__DecodeA64_Reserved", "decode_udf_perm_undef_aarch64_instrs_udf"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_umax_imm_aarch64_instrs_integer_arithmetic_max_min_umax_imm"⟩
              else
                if r < 1020 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg"⟩
            else
              if r < 1023 then
                if r < 1022 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_umin_imm_aarch64_instrs_integer_arithmetic_max_min_umin_imm"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned"⟩
              else
                if r < 1024 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
