/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

namespace IsaWitness.Std.Cycle.RegistryV2.Model
set_option autoImplicit false
@[expose] public section
universe u

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace Bridge

def SourceNames.page641 (r : Int) : Option (Key model) :=
  if r < 641 || r > 768 then none
  else
    if r < 705 then
      if r < 673 then
        if r < 657 then
          if r < 649 then
            if r < 645 then
              if r < 643 then
                if r < 642 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
              else
                if r < 644 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
            else
              if r < 647 then
                if r < 646 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩
              else
                if r < 648 then
                  some ⟨"__DecodeA64_LoadStore", "decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
          else
            if r < 653 then
              if r < 651 then
                if r < 650 then
                  some ⟨"__DecodeA64_LoadStore", "decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
              else
                if r < 652 then
                  some ⟨"__DecodeA64_LoadStore", "decode_strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx"⟩
            else
              if r < 655 then
                if r < 654 then
                  some ⟨"__DecodeA64_LoadStore", "decode_strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
              else
                if r < 656 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrb_reg_aarch64_instrs_memory_single_general_register"⟩
        else
          if r < 665 then
            if r < 661 then
              if r < 659 then
                if r < 658 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrh_reg_aarch64_instrs_memory_single_general_register"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsb_reg_aarch64_instrs_memory_single_general_register"⟩
              else
                if r < 660 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsh_reg_aarch64_instrs_memory_single_general_register"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldrsw_reg_aarch64_instrs_memory_single_general_register"⟩
            else
              if r < 663 then
                if r < 662 then
                  some ⟨"__DecodeA64_LoadStore", "decode_prfm_reg_aarch64_instrs_memory_single_general_register"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_str_reg_gen_aarch64_instrs_memory_single_general_register"⟩
              else
                if r < 664 then
                  some ⟨"__DecodeA64_LoadStore", "decode_strb_reg_aarch64_instrs_memory_single_general_register"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_strh_reg_aarch64_instrs_memory_single_general_register"⟩
          else
            if r < 669 then
              if r < 667 then
                if r < 666 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register"⟩
              else
                if r < 668 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldra_aarch64_instrs_memory_single_general_immediate_signed_pac"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp"⟩
            else
              if r < 671 then
                if r < 670 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
              else
                if r < 672 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
      else
        if r < 689 then
          if r < 681 then
            if r < 677 then
              if r < 675 then
                if r < 674 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
              else
                if r < 676 then
                  some ⟨"__DecodeA64_LoadStore", "decode_sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
            else
              if r < 679 then
                if r < 678 then
                  some ⟨"__DecodeA64_LoadStore", "decode_sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal"⟩
              else
                if r < 680 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
          else
            if r < 685 then
              if r < 683 then
                if r < 682 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
              else
                if r < 684 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
            else
              if r < 687 then
                if r < 686 then
                  some ⟨"__DecodeA64_LoadStore", "decode_ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
              else
                if r < 688 then
                  some ⟨"__DecodeA64_LoadStore", "decode_stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
        else
          if r < 697 then
            if r < 693 then
              if r < 691 then
                if r < 690 then
                  some ⟨"__DecodeA64_LoadStore", "decode_sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub"⟩
              else
                if r < 692 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum"⟩
            else
              if r < 695 then
                if r < 694 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int"⟩
              else
                if r < 696 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide"⟩
          else
            if r < 701 then
              if r < 699 then
                if r < 698 then
                  some ⟨"__DecodeA64_DataProcImm", "decode_movn_aarch64_instrs_integer_ins_ext_insert_movewide"⟩
                else
                  some ⟨"__DecodeA64_DataProcImm", "decode_movz_aarch64_instrs_integer_ins_ext_insert_movewide"⟩
              else
                if r < 700 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_mrrs_aarch64_instrs_system_register_system_128"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_msrr_aarch64_instrs_system_register_system_128"⟩
            else
              if r < 703 then
                if r < 702 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_mrs_aarch64_instrs_system_register_system"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_msr_reg_aarch64_instrs_system_register_system"⟩
              else
                if r < 704 then
                  some ⟨"__DecodeA64_BranchExcSys", "decode_msr_imm_aarch64_instrs_system_register_cpsr"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product"⟩
    else
      if r < 737 then
        if r < 721 then
          if r < 713 then
            if r < 709 then
              if r < 707 then
                if r < 706 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int"⟩
              else
                if r < 708 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_not_advsimd_aarch64_instrs_vector_arithmetic_unary_not"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_pacda_aarch64_instrs_integer_pac_pacda_dp_1src"⟩
            else
              if r < 711 then
                if r < 710 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_pacga_aarch64_instrs_integer_pac_pacga_dp_2src"⟩
              else
                if r < 712 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_pacia_aarch64_instrs_integer_pac_pacia_dp_1src"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_pacia_aarch64_instrs_integer_pac_pacia_hint"⟩
          else
            if r < 717 then
              if r < 715 then
                if r < 714 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_pacib_aarch64_instrs_integer_pac_pacib_dp_1src"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_pacib_aarch64_instrs_integer_pac_pacib_hint"⟩
              else
                if r < 716 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned"⟩
            else
              if r < 719 then
                if r < 718 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit"⟩
              else
                if r < 720 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_rbit_int_aarch64_instrs_integer_arithmetic_rbit"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwcas_aarch64_instrs_memory_rcw_cas"⟩
        else
          if r < 729 then
            if r < 725 then
              if r < 723 then
                if r < 722 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwcasp_aarch64_instrs_memory_rcw_cas_128"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwclr_aarch64_instrs_memory_rcw_ld_rcwclr"⟩
              else
                if r < 724 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwclrp_aarch64_instrs_memory_rcw_ld_128_rcwclrp"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwscas_aarch64_instrs_memory_rcws_cas"⟩
            else
              if r < 727 then
                if r < 726 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwscasp_aarch64_instrs_memory_rcws_cas_128"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwsclr_aarch64_instrs_memory_rcws_ld_rcwsclr"⟩
              else
                if r < 728 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwsclrp_aarch64_instrs_memory_rcws_ld_128_rcwsclrp"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwset_aarch64_instrs_memory_rcw_ld_rcwset"⟩
          else
            if r < 733 then
              if r < 731 then
                if r < 730 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwsetp_aarch64_instrs_memory_rcw_ld_128_rcwsetp"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwsset_aarch64_instrs_memory_rcws_ld_rcwsset"⟩
              else
                if r < 732 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwssetp_aarch64_instrs_memory_rcws_ld_128_rcwssetp"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwsswp_aarch64_instrs_memory_rcws_swp"⟩
            else
              if r < 735 then
                if r < 734 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwsswpp_aarch64_instrs_memory_rcws_swp_128"⟩
                else
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwswp_aarch64_instrs_memory_rcw_swp"⟩
              else
                if r < 736 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rcwswpp_aarch64_instrs_memory_rcw_swp_128"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_rev_aarch64_instrs_integer_arithmetic_rev"⟩
      else
        if r < 753 then
          if r < 745 then
            if r < 741 then
              if r < 739 then
                if r < 738 then
                  some ⟨"__DecodeA64_DataProcReg", "decode_rev16_int_aarch64_instrs_integer_arithmetic_rev"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_rev32_int_aarch64_instrs_integer_arithmetic_rev"⟩
              else
                if r < 740 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev"⟩
            else
              if r < 743 then
                if r < 742 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev"⟩
                else
                  some ⟨"__DecodeA64_DataProcReg", "decode_rmif_aarch64_instrs_integer_flags_rmif"⟩
              else
                if r < 744 then
                  some ⟨"__DecodeA64_LoadStore", "decode_rprfm_reg_aarch64_instrs_memory_single_general_range"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical"⟩
          else
            if r < 749 then
              if r < 747 then
                if r < 746 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff"⟩
              else
                if r < 748 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff"⟩
            else
              if r < 751 then
                if r < 750 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff"⟩
              else
                if r < 752 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff"⟩
        else
          if r < 761 then
            if r < 757 then
              if r < 755 then
                if r < 754 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise"⟩
              else
                if r < 756 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise"⟩
            else
              if r < 759 then
                if r < 758 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long"⟩
              else
                if r < 760 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long"⟩
          else
            if r < 765 then
              if r < 763 then
                if r < 762 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_saddlv_advsimd_aarch64_instrs_vector_reduce_add_long"⟩
              else
                if r < 764 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide"⟩
            else
              if r < 767 then
                if r < 766 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide"⟩
                else
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide"⟩
              else
                if r < 768 then
                  some ⟨"__DecodeA64_DataProcFPSIMD", "decode_usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide"⟩
                else
                  some ⟨"__DecodeA64_BranchExcSys", "decode_sb_aarch64_instrs_system_barriers_sb"⟩

end Bridge

end
end IsaWitness.Std.Cycle.RegistryV2.Model
