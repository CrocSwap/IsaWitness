/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.Data
import IsaWitness.Forms.Kit.Encode
import IsaWitness.Forms.Table.Encode0
import IsaWitness.Forms.Table.Encode1
import IsaWitness.Forms.Table.Encode2
import IsaWitness.Forms.Table.Encode3
import IsaWitness.Forms.Table.Encode4

/-!
# IsaWitness.Forms.Table.Encode: `encode_mask`, `encode_inj`, `encode_onto` for all 774 forms
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export
open IsaWitness.Std IsaWitness.Forms.Kit.Encode IsaWitness.Forms.Table

private theorem encValid (f : Form) (d : FormData f) (h : Export.data f = some d) :
    EncValid d := by
  cases f
  case abs_aarch64_instrs_integer_arithmetic_unary_abs => cases h; exact Encode0.e0_0
  case abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd =>
    cases h; exact Encode0.e0_1
  case abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd =>
    cases h; exact Encode0.e0_2
  case neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd =>
    cases h; exact Encode0.e0_3
  case neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd =>
    cases h; exact Encode0.e0_4
  case adc_aarch64_instrs_integer_arithmetic_add_sub_carry => cases h; exact Encode0.e0_5
  case adcs_aarch64_instrs_integer_arithmetic_add_sub_carry => cases h; exact Encode0.e0_6
  case sbc_aarch64_instrs_integer_arithmetic_add_sub_carry => cases h; exact Encode0.e0_7
  case sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry => cases h; exact Encode0.e0_8
  case add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd =>
    cases h; exact Encode0.e0_9
  case add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd =>
    cases h; exact Encode0.e0_10
  case sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd =>
    cases h; exact Encode0.e0_11
  case sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd =>
    cases h; exact Encode0.e0_12
  case add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg =>
    cases h; exact Encode0.e0_13
  case adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg =>
    cases h; exact Encode0.e0_14
  case sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg =>
    cases h; exact Encode0.e0_15
  case subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg =>
    cases h; exact Encode0.e0_16
  case add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate =>
    cases h; exact Encode0.e0_17
  case adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate =>
    cases h; exact Encode0.e0_18
  case sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate =>
    cases h; exact Encode0.e0_19
  case subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate =>
    cases h; exact Encode0.e0_20
  case add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg =>
    cases h; exact Encode0.e0_21
  case adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg =>
    cases h; exact Encode0.e0_22
  case sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg =>
    cases h; exact Encode0.e0_23
  case subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg =>
    cases h; exact Encode0.e0_24
  case addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow =>
    cases h; exact Encode0.e0_25
  case raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow =>
    cases h; exact Encode0.e0_26
  case rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow =>
    cases h; exact Encode0.e0_27
  case subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow =>
    cases h; exact Encode0.e0_28
  case addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair =>
    cases h; exact Encode0.e0_29
  case addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd => cases h; exact Encode0.e0_30
  case addv_advsimd_aarch64_instrs_vector_reduce_add_simd => cases h; exact Encode0.e0_31
  case adr_aarch64_instrs_integer_arithmetic_address_pc_rel => cases h; exact Encode0.e0_32
  case adrp_aarch64_instrs_integer_arithmetic_address_pc_rel => cases h; exact Encode0.e0_33
  case aesd_advsimd_aarch64_instrs_vector_crypto_aes_round => cases h; exact Encode0.e0_34
  case aese_advsimd_aarch64_instrs_vector_crypto_aes_round => cases h; exact Encode0.e0_35
  case aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix => cases h; exact Encode0.e0_36
  case aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix => cases h; exact Encode0.e0_37
  case and_log_imm_aarch64_instrs_integer_logical_immediate => cases h; exact Encode0.e0_38
  case ands_log_imm_aarch64_instrs_integer_logical_immediate => cases h; exact Encode0.e0_39
  case eor_log_imm_aarch64_instrs_integer_logical_immediate => cases h; exact Encode0.e0_40
  case orr_log_imm_aarch64_instrs_integer_logical_immediate => cases h; exact Encode0.e0_41
  case and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr =>
    cases h; exact Encode0.e0_42
  case bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr =>
    cases h; exact Encode0.e0_43
  case orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr =>
    cases h; exact Encode0.e0_44
  case orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr =>
    cases h; exact Encode0.e0_45
  case and_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact Encode0.e0_46
  case ands_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact Encode0.e0_47
  case bic_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact Encode0.e0_48
  case bics_aarch64_instrs_integer_logical_shiftedreg => cases h; exact Encode0.e0_49
  case eon_aarch64_instrs_integer_logical_shiftedreg => cases h; exact Encode0.e0_50
  case eor_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact Encode0.e0_51
  case orn_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact Encode0.e0_52
  case orr_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact Encode0.e0_53
  case asrv_aarch64_instrs_integer_shift_variable => cases h; exact Encode0.e0_54
  case lslv_aarch64_instrs_integer_shift_variable => cases h; exact Encode0.e0_55
  case lsrv_aarch64_instrs_integer_shift_variable => cases h; exact Encode0.e0_56
  case rorv_aarch64_instrs_integer_shift_variable => cases h; exact Encode0.e0_57
  case autda_aarch64_instrs_integer_pac_autda_dp_1src => cases h; exact Encode0.e0_58
  case autdb_aarch64_instrs_integer_pac_autdb_dp_1src => cases h; exact Encode0.e0_59
  case autia_aarch64_instrs_integer_pac_autia_dp_1src => cases h; exact Encode0.e0_60
  case autia_aarch64_instrs_integer_pac_autia_hint => cases h; exact Encode0.e0_61
  case autib_aarch64_instrs_integer_pac_autib_dp_1src => cases h; exact Encode0.e0_62
  case autib_aarch64_instrs_integer_pac_autib_hint => cases h; exact Encode0.e0_63
  case axflag_aarch64_instrs_integer_flags_axflag => cases h; exact Encode0.e0_64
  case b_uncond_aarch64_instrs_branch_unconditional_immediate => cases h; exact Encode0.e0_65
  case bl_aarch64_instrs_branch_unconditional_immediate => cases h; exact Encode0.e0_66
  case b_cond_aarch64_instrs_branch_conditional_cond => cases h; exact Encode0.e0_67
  case bc_cond_aarch64_instrs_branch_conditional_hinted => cases h; exact Encode0.e0_68
  case bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax => cases h; exact Encode0.e0_69
  case bfm_aarch64_instrs_integer_bitfield => cases h; exact Encode0.e0_70
  case sbfm_aarch64_instrs_integer_bitfield => cases h; exact Encode0.e0_71
  case ubfm_aarch64_instrs_integer_bitfield => cases h; exact Encode0.e0_72
  case bic_advsimd_imm_aarch64_instrs_vector_logical => cases h; exact Encode0.e0_73
  case movi_advsimd_aarch64_instrs_vector_logical => cases h; exact Encode0.e0_74
  case mvni_advsimd_aarch64_instrs_vector_logical => cases h; exact Encode0.e0_75
  case orr_advsimd_imm_aarch64_instrs_vector_logical => cases h; exact Encode0.e0_76
  case bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor =>
    cases h; exact Encode0.e0_77
  case bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor =>
    cases h; exact Encode0.e0_78
  case bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor =>
    cases h; exact Encode0.e0_79
  case eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor =>
    cases h; exact Encode0.e0_80
  case blr_aarch64_instrs_branch_unconditional_register => cases h; exact Encode0.e0_81
  case blra_aarch64_instrs_branch_unconditional_register => cases h; exact Encode0.e0_82
  case br_aarch64_instrs_branch_unconditional_register => cases h; exact Encode0.e0_83
  case bra_aarch64_instrs_branch_unconditional_register => cases h; exact Encode0.e0_84
  case ret_aarch64_instrs_branch_unconditional_register => cases h; exact Encode0.e0_85
  case reta_aarch64_instrs_branch_unconditional_register => cases h; exact Encode0.e0_86
  case brk_aarch64_instrs_system_exceptions_debug_breakpoint => cases h; exact Encode0.e0_87
  case bti_aarch64_instrs_system_hints => cases h; exact Encode0.e0_88
  case chkfeat_aarch64_instrs_system_hints => cases h; exact Encode0.e0_89
  case clrbhb_aarch64_instrs_system_hints => cases h; exact Encode0.e0_90
  case csdb_aarch64_instrs_system_hints => cases h; exact Encode0.e0_91
  case dgh_aarch64_instrs_system_hints => cases h; exact Encode0.e0_92
  case esb_aarch64_instrs_system_hints => cases h; exact Encode0.e0_93
  case gcsb_aarch64_instrs_system_hints => cases h; exact Encode0.e0_94
  case hint_aarch64_instrs_system_hints => cases h; exact Encode0.e0_95
  case nop_aarch64_instrs_system_hints => cases h; exact Encode0.e0_96
  case psb_aarch64_instrs_system_hints => cases h; exact Encode0.e0_97
  case sev_aarch64_instrs_system_hints => cases h; exact Encode0.e0_98
  case sevl_aarch64_instrs_system_hints => cases h; exact Encode0.e0_99
  case tsb_aarch64_instrs_system_hints => cases h; exact Encode0.e0_100
  case wfe_aarch64_instrs_system_hints => cases h; exact Encode0.e0_101
  case wfi_aarch64_instrs_system_hints => cases h; exact Encode0.e0_102
  case yield_aarch64_instrs_system_hints => cases h; exact Encode0.e0_103
  case cas_aarch64_instrs_memory_atomicops_cas_single => cases h; exact Encode0.e0_104
  case casb_aarch64_instrs_memory_atomicops_cas_single => cases h; exact Encode0.e0_105
  case cash_aarch64_instrs_memory_atomicops_cas_single => cases h; exact Encode0.e0_106
  case cbnz_aarch64_instrs_branch_conditional_compare => cases h; exact Encode0.e0_107
  case cbz_aarch64_instrs_branch_conditional_compare => cases h; exact Encode0.e0_108
  case ccmn_reg_aarch64_instrs_integer_conditional_compare_register => cases h; exact Encode0.e0_109
  case ccmp_reg_aarch64_instrs_integer_conditional_compare_register => cases h; exact Encode0.e0_110
  case ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate =>
    cases h; exact Encode0.e0_111
  case ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate =>
    cases h; exact Encode0.e0_112
  case cfinv_aarch64_instrs_integer_flags_cfinv => cases h; exact Encode0.e0_113
  case cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz => cases h; exact Encode0.e0_114
  case clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz => cases h; exact Encode0.e0_115
  case cls_int_aarch64_instrs_integer_arithmetic_cnt => cases h; exact Encode0.e0_116
  case clz_int_aarch64_instrs_integer_arithmetic_cnt => cases h; exact Encode0.e0_117
  case cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd =>
    cases h; exact Encode0.e0_118
  case cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd =>
    cases h; exact Encode0.e0_119
  case cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd =>
    cases h; exact Encode0.e0_120
  case cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd =>
    cases h; exact Encode0.e0_121
  case cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd =>
    cases h; exact Encode0.e0_122
  case cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd =>
    cases h; exact Encode0.e0_123
  case cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd =>
    cases h; exact Encode0.e0_124
  case cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd =>
    cases h; exact Encode0.e0_125
  case cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd =>
    cases h; exact Encode0.e0_126
  case cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd =>
    cases h; exact Encode0.e0_127
  case cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd =>
    cases h; exact Encode0.e0_128
  case cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd =>
    cases h; exact Encode0.e0_129
  case cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd =>
    cases h; exact Encode0.e0_130
  case cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd =>
    cases h; exact Encode0.e0_131
  case cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd =>
    cases h; exact Encode0.e0_132
  case cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd =>
    cases h; exact Encode0.e0_133
  case cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd =>
    cases h; exact Encode0.e0_134
  case cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd =>
    cases h; exact Encode0.e0_135
  case cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd =>
    cases h; exact Encode0.e0_136
  case cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd =>
    cases h; exact Encode0.e0_137
  case cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd =>
    cases h; exact Encode0.e0_138
  case cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd =>
    cases h; exact Encode0.e0_139
  case cnt_aarch64_instrs_integer_arithmetic_unary_cnt => cases h; exact Encode0.e0_140
  case cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt => cases h; exact Encode0.e0_141
  case crc32_aarch64_instrs_integer_crc => cases h; exact Encode0.e0_142
  case crc32c_aarch64_instrs_integer_crc => cases h; exact Encode0.e0_143
  case csel_aarch64_instrs_integer_conditional_select => cases h; exact Encode0.e0_144
  case csinc_aarch64_instrs_integer_conditional_select => cases h; exact Encode0.e0_145
  case csinv_aarch64_instrs_integer_conditional_select => cases h; exact Encode0.e0_146
  case csneg_aarch64_instrs_integer_conditional_select => cases h; exact Encode0.e0_147
  case ctz_aarch64_instrs_integer_arithmetic_unary_ctz => cases h; exact Encode0.e0_148
  case dmb_aarch64_instrs_system_barriers_dmb => cases h; exact Encode0.e0_149
  case drps_aarch64_instrs_branch_unconditional_dret => cases h; exact Encode0.e0_150
  case dsb_aarch64_instrs_system_barriers_dsb => cases h; exact Encode0.e0_151
  case dsb_aarch64_instrs_system_barriers_dsb_nxs => cases h; exact Encode0.e0_152
  case dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd =>
    cases h; exact Encode0.e0_153
  case dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd =>
    cases h; exact Encode0.e0_154
  case dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup => cases h; exact Encode1.e1_0
  case eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3 => cases h; exact Encode1.e1_1
  case eret_aarch64_instrs_branch_unconditional_eret => cases h; exact Encode1.e1_2
  case ereta_aarch64_instrs_branch_unconditional_eret => cases h; exact Encode1.e1_3
  case ext_advsimd_aarch64_instrs_vector_transfer_vector_extract => cases h; exact Encode1.e1_4
  case extr_aarch64_instrs_integer_ins_ext_extract_immediate => cases h; exact Encode1.e1_5
  case fabs_float_aarch64_instrs_float_arithmetic_unary => cases h; exact Encode1.e1_6
  case fmov_float_aarch64_instrs_float_arithmetic_unary => cases h; exact Encode1.e1_7
  case fneg_float_aarch64_instrs_float_arithmetic_unary => cases h; exact Encode1.e1_8
  case fccmp_float_aarch64_instrs_float_compare_cond => cases h; exact Encode1.e1_9
  case fccmpe_float_aarch64_instrs_float_compare_cond => cases h; exact Encode1.e1_10
  case fcmp_float_aarch64_instrs_float_compare_uncond => cases h; exact Encode1.e1_11
  case fcmpe_float_aarch64_instrs_float_compare_uncond => cases h; exact Encode1.e1_12
  case fcsel_float_aarch64_instrs_float_move_fp_select => cases h; exact Encode1.e1_13
  case fcvt_float_aarch64_instrs_float_convert_fp => cases h; exact Encode1.e1_14
  case fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd =>
    cases h; exact Encode1.e1_15
  case fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd =>
    cases h; exact Encode1.e1_16
  case fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd =>
    cases h; exact Encode1.e1_17
  case fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd =>
    cases h; exact Encode1.e1_18
  case fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd =>
    cases h; exact Encode1.e1_19
  case fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd =>
    cases h; exact Encode1.e1_20
  case fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd =>
    cases h; exact Encode1.e1_21
  case fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd =>
    cases h; exact Encode1.e1_22
  case fcvtas_float_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_23
  case fcvtau_float_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_24
  case fcvtms_float_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_25
  case fcvtmu_float_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_26
  case fcvtns_float_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_27
  case fcvtnu_float_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_28
  case fcvtps_float_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_29
  case fcvtpu_float_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_30
  case fcvtzs_float_int_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_31
  case fcvtzu_float_int_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_32
  case fjcvtzs_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_33
  case fmov_float_gen_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_34
  case scvtf_float_int_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_35
  case ucvtf_float_int_aarch64_instrs_float_convert_int => cases h; exact Encode1.e1_36
  case fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen =>
    cases h; exact Encode1.e1_37
  case fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_38
  case fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_39
  case fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_40
  case fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_41
  case fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_42
  case fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_43
  case fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_44
  case fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_45
  case fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_46
  case fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_47
  case fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_48
  case fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_49
  case fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_50
  case fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_51
  case fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_52
  case fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_53
  case fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_54
  case fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_55
  case fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_56
  case fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_57
  case fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_58
  case fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_59
  case fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_60
  case fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_61
  case fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_62
  case fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_63
  case fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_64
  case fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_65
  case fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_66
  case fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact Encode1.e1_67
  case fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_68
  case fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact Encode1.e1_69
  case fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow =>
    cases h; exact Encode1.e1_70
  case fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd =>
    cases h; exact Encode1.e1_71
  case fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd =>
    cases h; exact Encode1.e1_72
  case fcvtzs_float_fix_aarch64_instrs_float_convert_fix => cases h; exact Encode1.e1_73
  case fcvtzu_float_fix_aarch64_instrs_float_convert_fix => cases h; exact Encode1.e1_74
  case scvtf_float_fix_aarch64_instrs_float_convert_fix => cases h; exact Encode1.e1_75
  case ucvtf_float_fix_aarch64_instrs_float_convert_fix => cases h; exact Encode1.e1_76
  case fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd =>
    cases h; exact Encode1.e1_77
  case fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd =>
    cases h; exact Encode1.e1_78
  case fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd =>
    cases h; exact Encode1.e1_79
  case fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd =>
    cases h; exact Encode1.e1_80
  case fmov_advsimd_aarch64_instrs_vector_fp16_movi => cases h; exact Encode1.e1_81
  case fmov_advsimd_aarch64_instrs_vector_logical => cases h; exact Encode1.e1_82
  case fmov_float_imm_aarch64_instrs_float_move_fp_imm => cases h; exact Encode1.e1_83
  case frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 =>
    cases h; exact Encode1.e1_84
  case frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 =>
    cases h; exact Encode1.e1_85
  case frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 =>
    cases h; exact Encode1.e1_86
  case frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 =>
    cases h; exact Encode1.e1_87
  case frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 =>
    cases h; exact Encode1.e1_88
  case frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 =>
    cases h; exact Encode1.e1_89
  case frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 =>
    cases h; exact Encode1.e1_90
  case frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 =>
    cases h; exact Encode1.e1_91
  case frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact Encode1.e1_92
  case frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact Encode1.e1_93
  case frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact Encode1.e1_94
  case frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact Encode1.e1_95
  case frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact Encode1.e1_96
  case frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact Encode1.e1_97
  case frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact Encode1.e1_98
  case frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact Encode1.e1_99
  case frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact Encode1.e1_100
  case frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact Encode1.e1_101
  case frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact Encode1.e1_102
  case frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact Encode1.e1_103
  case frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact Encode1.e1_104
  case frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact Encode1.e1_105
  case frinta_float_aarch64_instrs_float_arithmetic_round_frint => cases h; exact Encode1.e1_106
  case frinti_float_aarch64_instrs_float_arithmetic_round_frint => cases h; exact Encode1.e1_107
  case frintm_float_aarch64_instrs_float_arithmetic_round_frint => cases h; exact Encode1.e1_108
  case frintn_float_aarch64_instrs_float_arithmetic_round_frint => cases h; exact Encode1.e1_109
  case frintp_float_aarch64_instrs_float_arithmetic_round_frint => cases h; exact Encode1.e1_110
  case frintx_float_aarch64_instrs_float_arithmetic_round_frint => cases h; exact Encode1.e1_111
  case frintz_float_aarch64_instrs_float_arithmetic_round_frint => cases h; exact Encode1.e1_112
  case hlt_aarch64_instrs_system_exceptions_debug_halt => cases h; exact Encode1.e1_113
  case hvc_aarch64_instrs_system_exceptions_runtime_hvc => cases h; exact Encode1.e1_114
  case ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert => cases h; exact Encode1.e1_115
  case ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert =>
    cases h; exact Encode1.e1_116
  case isb_aarch64_instrs_system_barriers_isb => cases h; exact Encode1.e1_117
  case ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_118
  case ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact Encode1.e1_119
  case ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_120
  case ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc => cases h; exact Encode1.e1_121
  case ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_122
  case ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact Encode1.e1_123
  case ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_124
  case ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc => cases h; exact Encode1.e1_125
  case ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_126
  case ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact Encode1.e1_127
  case ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_128
  case ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc => cases h; exact Encode1.e1_129
  case ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_130
  case ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact Encode1.e1_131
  case ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_132
  case ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc => cases h; exact Encode1.e1_133
  case st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_134
  case st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact Encode1.e1_135
  case st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_136
  case st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact Encode1.e1_137
  case st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_138
  case st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact Encode1.e1_139
  case st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact Encode1.e1_140
  case st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact Encode1.e1_141
  case ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => cases h; exact Encode1.e1_142
  case ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact Encode1.e1_143
  case ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => cases h; exact Encode1.e1_144
  case ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact Encode1.e1_145
  case ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => cases h; exact Encode1.e1_146
  case ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact Encode1.e1_147
  case ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => cases h; exact Encode1.e1_148
  case ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact Encode1.e1_149
  case st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => cases h; exact Encode1.e1_150
  case st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact Encode1.e1_151
  case st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => cases h; exact Encode1.e1_152
  case st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact Encode1.e1_153
  case st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => cases h; exact Encode1.e1_154
  case st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact Encode2.e2_0
  case st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => cases h; exact Encode2.e2_1
  case st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact Encode2.e2_2
  case ld64b_aarch64_instrs_memory_atomicops_ld_acc => cases h; exact Encode2.e2_3
  case ldadd_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_4
  case ldaddb_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_5
  case ldaddh_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_6
  case ldclr_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_7
  case ldclrb_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_8
  case ldclrh_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_9
  case ldeor_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_10
  case ldeorb_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_11
  case ldeorh_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_12
  case ldset_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_13
  case ldsetb_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_14
  case ldseth_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_15
  case ldsmax_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_16
  case ldsmaxb_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_17
  case ldsmaxh_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_18
  case ldsmin_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_19
  case ldsminb_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_20
  case ldsminh_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_21
  case ldumax_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_22
  case ldumaxb_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_23
  case ldumaxh_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_24
  case ldumin_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_25
  case lduminb_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_26
  case lduminh_aarch64_instrs_memory_atomicops_ld => cases h; exact Encode2.e2_27
  case ldapr_aarch64_instrs_memory_ordered_rcpc => cases h; exact Encode2.e2_28
  case ldapr_aarch64_instrs_memory_ordered_rcpc_writeback => cases h; exact Encode2.e2_29
  case ldaprb_aarch64_instrs_memory_ordered_rcpc => cases h; exact Encode2.e2_30
  case ldaprh_aarch64_instrs_memory_ordered_rcpc => cases h; exact Encode2.e2_31
  case ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_32
  case ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_33
  case ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_34
  case ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_35
  case ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_36
  case ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_37
  case stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_38
  case stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_39
  case stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact Encode2.e2_40
  case ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered =>
    cases h; exact Encode2.e2_41
  case stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered =>
    cases h; exact Encode2.e2_42
  case ldar_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_43
  case ldarb_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_44
  case ldarh_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_45
  case ldlar_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_46
  case ldlarb_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_47
  case ldlarh_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_48
  case stllr_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_49
  case stllrb_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_50
  case stllrh_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_51
  case stlr_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_52
  case stlr_aarch64_instrs_memory_ordered_writeback => cases h; exact Encode2.e2_53
  case stlrb_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_54
  case stlrh_aarch64_instrs_memory_ordered => cases h; exact Encode2.e2_55
  case ldaxp_aarch64_instrs_memory_exclusive_pair => cases h; exact Encode2.e2_56
  case ldxp_aarch64_instrs_memory_exclusive_pair => cases h; exact Encode2.e2_57
  case stlxp_aarch64_instrs_memory_exclusive_pair => cases h; exact Encode2.e2_58
  case stxp_aarch64_instrs_memory_exclusive_pair => cases h; exact Encode2.e2_59
  case ldaxr_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_60
  case ldaxrb_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_61
  case ldaxrh_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_62
  case ldxr_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_63
  case ldxrb_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_64
  case ldxrh_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_65
  case stlxr_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_66
  case stlxrb_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_67
  case stlxrh_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_68
  case stxr_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_69
  case stxrb_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_70
  case stxrh_aarch64_instrs_memory_exclusive_single => cases h; exact Encode2.e2_71
  case ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp => cases h; exact Encode2.e2_72
  case ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc => cases h; exact Encode2.e2_73
  case stnp_gen_aarch64_instrs_memory_pair_general_no_alloc => cases h; exact Encode2.e2_74
  case ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc => cases h; exact Encode2.e2_75
  case stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc => cases h; exact Encode2.e2_76
  case ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx => cases h; exact Encode2.e2_77
  case ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx => cases h; exact Encode2.e2_78
  case ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset => cases h; exact Encode2.e2_79
  case stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx => cases h; exact Encode2.e2_80
  case stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx => cases h; exact Encode2.e2_81
  case stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset => cases h; exact Encode2.e2_82
  case ldp_gen_aarch64_instrs_memory_pair_general_post_idx => cases h; exact Encode2.e2_83
  case ldp_gen_aarch64_instrs_memory_pair_general_pre_idx => cases h; exact Encode2.e2_84
  case ldp_gen_aarch64_instrs_memory_pair_general_offset => cases h; exact Encode2.e2_85
  case ldpsw_aarch64_instrs_memory_pair_general_post_idx => cases h; exact Encode2.e2_86
  case ldpsw_aarch64_instrs_memory_pair_general_pre_idx => cases h; exact Encode2.e2_87
  case ldpsw_aarch64_instrs_memory_pair_general_offset => cases h; exact Encode2.e2_88
  case stp_gen_aarch64_instrs_memory_pair_general_post_idx => cases h; exact Encode2.e2_89
  case stp_gen_aarch64_instrs_memory_pair_general_pre_idx => cases h; exact Encode2.e2_90
  case stp_gen_aarch64_instrs_memory_pair_general_offset => cases h; exact Encode2.e2_91
  case ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_92
  case ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_93
  case ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned =>
    cases h; exact Encode2.e2_94
  case str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_95
  case str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_96
  case str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned =>
    cases h; exact Encode2.e2_97
  case ldr_lit_gen_aarch64_instrs_memory_literal_general => cases h; exact Encode2.e2_98
  case ldrsw_lit_aarch64_instrs_memory_literal_general => cases h; exact Encode2.e2_99
  case prfm_lit_aarch64_instrs_memory_literal_general => cases h; exact Encode2.e2_100
  case ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp => cases h; exact Encode2.e2_101
  case ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_102
  case ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_103
  case ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_104
  case ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_105
  case ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_106
  case ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_107
  case ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_108
  case ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_109
  case ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_110
  case ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_111
  case ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_112
  case ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_113
  case ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_114
  case ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_115
  case ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_116
  case ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_117
  case ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_118
  case ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_119
  case str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_120
  case str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_121
  case str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_122
  case strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_123
  case strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_124
  case strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_125
  case strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact Encode2.e2_126
  case strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact Encode2.e2_127
  case strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode2.e2_128
  case ldr_reg_gen_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_129
  case ldrb_reg_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_130
  case ldrh_reg_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_131
  case ldrsb_reg_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_132
  case ldrsh_reg_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_133
  case ldrsw_reg_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_134
  case prfm_reg_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_135
  case str_reg_gen_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_136
  case strb_reg_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_137
  case strh_reg_aarch64_instrs_memory_single_general_register => cases h; exact Encode2.e2_138
  case ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register => cases h; exact Encode2.e2_139
  case str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register => cases h; exact Encode2.e2_140
  case ldra_aarch64_instrs_memory_single_general_immediate_signed_pac =>
    cases h; exact Encode2.e2_141
  case ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp => cases h; exact Encode2.e2_142
  case ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_143
  case ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_144
  case ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_145
  case ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_146
  case ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_147
  case ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_148
  case sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_149
  case sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_150
  case sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact Encode2.e2_151
  case ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal =>
    cases h; exact Encode2.e2_152
  case stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal =>
    cases h; exact Encode2.e2_153
  case ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode2.e2_154
  case ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_0
  case ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_1
  case ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_2
  case ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_3
  case ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_4
  case prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_5
  case stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_6
  case sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_7
  case sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact Encode3.e3_8
  case madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub => cases h; exact Encode3.e3_9
  case msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub => cases h; exact Encode3.e3_10
  case mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum =>
    cases h; exact Encode3.e3_11
  case mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum =>
    cases h; exact Encode3.e3_12
  case mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int =>
    cases h; exact Encode3.e3_13
  case mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int =>
    cases h; exact Encode3.e3_14
  case movk_aarch64_instrs_integer_ins_ext_insert_movewide => cases h; exact Encode3.e3_15
  case movn_aarch64_instrs_integer_ins_ext_insert_movewide => cases h; exact Encode3.e3_16
  case movz_aarch64_instrs_integer_ins_ext_insert_movewide => cases h; exact Encode3.e3_17
  case mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product =>
    cases h; exact Encode3.e3_18
  case pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product =>
    cases h; exact Encode3.e3_19
  case mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int =>
    cases h; exact Encode3.e3_20
  case not_advsimd_aarch64_instrs_vector_arithmetic_unary_not => cases h; exact Encode3.e3_21
  case pacda_aarch64_instrs_integer_pac_pacda_dp_1src => cases h; exact Encode3.e3_22
  case pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src => cases h; exact Encode3.e3_23
  case pacga_aarch64_instrs_integer_pac_pacga_dp_2src => cases h; exact Encode3.e3_24
  case pacia_aarch64_instrs_integer_pac_pacia_dp_1src => cases h; exact Encode3.e3_25
  case pacia_aarch64_instrs_integer_pac_pacia_hint => cases h; exact Encode3.e3_26
  case pacib_aarch64_instrs_integer_pac_pacib_dp_1src => cases h; exact Encode3.e3_27
  case pacib_aarch64_instrs_integer_pac_pacib_hint => cases h; exact Encode3.e3_28
  case pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly =>
    cases h; exact Encode3.e3_29
  case prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact Encode3.e3_30
  case rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1 => cases h; exact Encode3.e3_31
  case rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit => cases h; exact Encode3.e3_32
  case rbit_int_aarch64_instrs_integer_arithmetic_rbit => cases h; exact Encode3.e3_33
  case rev_aarch64_instrs_integer_arithmetic_rev => cases h; exact Encode3.e3_34
  case rev16_int_aarch64_instrs_integer_arithmetic_rev => cases h; exact Encode3.e3_35
  case rev32_int_aarch64_instrs_integer_arithmetic_rev => cases h; exact Encode3.e3_36
  case rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => cases h; exact Encode3.e3_37
  case rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => cases h; exact Encode3.e3_38
  case rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => cases h; exact Encode3.e3_39
  case rmif_aarch64_instrs_integer_flags_rmif => cases h; exact Encode3.e3_40
  case rprfm_reg_aarch64_instrs_memory_single_general_range => cases h; exact Encode3.e3_41
  case rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical =>
    cases h; exact Encode3.e3_42
  case shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical => cases h; exact Encode3.e3_43
  case saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff =>
    cases h; exact Encode3.e3_44
  case sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff =>
    cases h; exact Encode3.e3_45
  case uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff =>
    cases h; exact Encode3.e3_46
  case uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff =>
    cases h; exact Encode3.e3_47
  case sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff =>
    cases h; exact Encode3.e3_48
  case sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff =>
    cases h; exact Encode3.e3_49
  case uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff =>
    cases h; exact Encode3.e3_50
  case uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff =>
    cases h; exact Encode3.e3_51
  case sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise =>
    cases h; exact Encode3.e3_52
  case saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise =>
    cases h; exact Encode3.e3_53
  case uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise =>
    cases h; exact Encode3.e3_54
  case uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise =>
    cases h; exact Encode3.e3_55
  case saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long =>
    cases h; exact Encode3.e3_56
  case ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long =>
    cases h; exact Encode3.e3_57
  case uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long =>
    cases h; exact Encode3.e3_58
  case usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long =>
    cases h; exact Encode3.e3_59
  case saddlv_advsimd_aarch64_instrs_vector_reduce_add_long => cases h; exact Encode3.e3_60
  case uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long => cases h; exact Encode3.e3_61
  case saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide =>
    cases h; exact Encode3.e3_62
  case ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide =>
    cases h; exact Encode3.e3_63
  case uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide =>
    cases h; exact Encode3.e3_64
  case usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide =>
    cases h; exact Encode3.e3_65
  case sb_aarch64_instrs_system_barriers_sb => cases h; exact Encode3.e3_66
  case scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd => cases h; exact Encode3.e3_67
  case scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd => cases h; exact Encode3.e3_68
  case ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd => cases h; exact Encode3.e3_69
  case ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd => cases h; exact Encode3.e3_70
  case scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd =>
    cases h; exact Encode3.e3_71
  case scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd =>
    cases h; exact Encode3.e3_72
  case scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd =>
    cases h; exact Encode3.e3_73
  case scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd =>
    cases h; exact Encode3.e3_74
  case ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd =>
    cases h; exact Encode3.e3_75
  case ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd =>
    cases h; exact Encode3.e3_76
  case ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd =>
    cases h; exact Encode3.e3_77
  case ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd =>
    cases h; exact Encode3.e3_78
  case sdiv_aarch64_instrs_integer_arithmetic_div => cases h; exact Encode3.e3_79
  case udiv_aarch64_instrs_integer_arithmetic_div => cases h; exact Encode3.e3_80
  case sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp =>
    cases h; exact Encode3.e3_81
  case udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp =>
    cases h; exact Encode3.e3_82
  case sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp =>
    cases h; exact Encode3.e3_83
  case udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp =>
    cases h; exact Encode3.e3_84
  case setf_aarch64_instrs_integer_flags_setf => cases h; exact Encode3.e3_85
  case sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose =>
    cases h; exact Encode3.e3_86
  case sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash => cases h; exact Encode3.e3_87
  case sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority =>
    cases h; exact Encode3.e3_88
  case sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity =>
    cases h; exact Encode3.e3_89
  case sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 =>
    cases h; exact Encode3.e3_90
  case sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 =>
    cases h; exact Encode3.e3_91
  case sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash =>
    cases h; exact Encode3.e3_92
  case sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash =>
    cases h; exact Encode3.e3_93
  case sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 =>
    cases h; exact Encode3.e3_94
  case sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 =>
    cases h; exact Encode3.e3_95
  case sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h => cases h; exact Encode3.e3_96
  case sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2 => cases h; exact Encode3.e3_97
  case sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0 =>
    cases h; exact Encode3.e3_98
  case sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1 =>
    cases h; exact Encode3.e3_99
  case shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating =>
    cases h; exact Encode3.e3_100
  case uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating =>
    cases h; exact Encode3.e3_101
  case shl_advsimd_aarch64_instrs_vector_shift_left_sisd => cases h; exact Encode3.e3_102
  case shl_advsimd_aarch64_instrs_vector_shift_left_simd => cases h; exact Encode3.e3_103
  case shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift => cases h; exact Encode3.e3_104
  case shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int =>
    cases h; exact Encode3.e3_105
  case uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int =>
    cases h; exact Encode3.e3_106
  case sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd => cases h; exact Encode3.e3_107
  case sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd => cases h; exact Encode3.e3_108
  case sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1 => cases h; exact Encode3.e3_109
  case sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2 => cases h; exact Encode3.e3_110
  case sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1 => cases h; exact Encode3.e3_111
  case sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a => cases h; exact Encode3.e3_112
  case sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b => cases h; exact Encode3.e3_113
  case sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a => cases h; exact Encode3.e3_114
  case sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b => cases h; exact Encode3.e3_115
  case sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc => cases h; exact Encode3.e3_116
  case sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey => cases h; exact Encode3.e3_117
  case smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => cases h; exact Encode3.e3_118
  case smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => cases h; exact Encode3.e3_119
  case umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => cases h; exact Encode3.e3_120
  case umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => cases h; exact Encode3.e3_121
  case smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg => cases h; exact Encode3.e3_122
  case smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single =>
    cases h; exact Encode3.e3_123
  case smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single =>
    cases h; exact Encode3.e3_124
  case umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single =>
    cases h; exact Encode3.e3_125
  case umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single =>
    cases h; exact Encode3.e3_126
  case smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair =>
    cases h; exact Encode3.e3_127
  case sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair =>
    cases h; exact Encode3.e3_128
  case umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair =>
    cases h; exact Encode3.e3_129
  case uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair =>
    cases h; exact Encode3.e3_130
  case smaxv_advsimd_aarch64_instrs_vector_reduce_int_max => cases h; exact Encode3.e3_131
  case sminv_advsimd_aarch64_instrs_vector_reduce_int_max => cases h; exact Encode3.e3_132
  case umaxv_advsimd_aarch64_instrs_vector_reduce_int_max => cases h; exact Encode3.e3_133
  case uminv_advsimd_aarch64_instrs_vector_reduce_int_max => cases h; exact Encode3.e3_134
  case smc_aarch64_instrs_system_exceptions_runtime_smc => cases h; exact Encode3.e3_135
  case smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg => cases h; exact Encode3.e3_136
  case smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum =>
    cases h; exact Encode3.e3_137
  case smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum =>
    cases h; exact Encode3.e3_138
  case umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum =>
    cases h; exact Encode3.e3_139
  case umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum =>
    cases h; exact Encode3.e3_140
  case smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long =>
    cases h; exact Encode3.e3_141
  case smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long =>
    cases h; exact Encode3.e3_142
  case umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long =>
    cases h; exact Encode3.e3_143
  case umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long =>
    cases h; exact Encode3.e3_144
  case smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed =>
    cases h; exact Encode3.e3_145
  case smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi =>
    cases h; exact Encode3.e3_146
  case umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi =>
    cases h; exact Encode3.e3_147
  case smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product =>
    cases h; exact Encode3.e3_148
  case umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product =>
    cases h; exact Encode3.e3_149
  case smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long =>
    cases h; exact Encode3.e3_150
  case umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long =>
    cases h; exact Encode3.e3_151
  case sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd =>
    cases h; exact Encode3.e3_152
  case sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd =>
    cases h; exact Encode3.e3_153
  case sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd =>
    cases h; exact Encode3.e3_154
  case sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd =>
    cases h; exact Encode4.e4_0
  case sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd =>
    cases h; exact Encode4.e4_1
  case sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd =>
    cases h; exact Encode4.e4_2
  case uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd =>
    cases h; exact Encode4.e4_3
  case uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd =>
    cases h; exact Encode4.e4_4
  case sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd =>
    cases h; exact Encode4.e4_5
  case sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd =>
    cases h; exact Encode4.e4_6
  case sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd =>
    cases h; exact Encode4.e4_7
  case sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd =>
    cases h; exact Encode4.e4_8
  case sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd =>
    cases h; exact Encode4.e4_9
  case sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd =>
    cases h; exact Encode4.e4_10
  case sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd =>
    cases h; exact Encode4.e4_11
  case sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd =>
    cases h; exact Encode4.e4_12
  case sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd =>
    cases h; exact Encode4.e4_13
  case sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd =>
    cases h; exact Encode4.e4_14
  case sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd =>
    cases h; exact Encode4.e4_15
  case sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd =>
    cases h; exact Encode4.e4_16
  case sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd =>
    cases h; exact Encode4.e4_17
  case sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd =>
    cases h; exact Encode4.e4_18
  case sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd =>
    cases h; exact Encode4.e4_19
  case sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd =>
    cases h; exact Encode4.e4_20
  case sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd =>
    cases h; exact Encode4.e4_21
  case sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd =>
    cases h; exact Encode4.e4_22
  case sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd =>
    cases h; exact Encode4.e4_23
  case sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd =>
    cases h; exact Encode4.e4_24
  case
    sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    =>
    cases h; exact Encode4.e4_25
  case
    sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    =>
    cases h; exact Encode4.e4_26
  case
    sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    =>
    cases h; exact Encode4.e4_27
  case
    sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    =>
    cases h; exact Encode4.e4_28
  case sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd =>
    cases h; exact Encode4.e4_29
  case sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd =>
    cases h; exact Encode4.e4_30
  case sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd =>
    cases h; exact Encode4.e4_31
  case sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd =>
    cases h; exact Encode4.e4_32
  case sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact Encode4.e4_33
  case sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact Encode4.e4_34
  case sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact Encode4.e4_35
  case sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact Encode4.e4_36
  case srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact Encode4.e4_37
  case srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact Encode4.e4_38
  case sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact Encode4.e4_39
  case sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact Encode4.e4_40
  case uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact Encode4.e4_41
  case uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact Encode4.e4_42
  case uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact Encode4.e4_43
  case uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact Encode4.e4_44
  case urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact Encode4.e4_45
  case urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact Encode4.e4_46
  case ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact Encode4.e4_47
  case ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact Encode4.e4_48
  case sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =>
    cases h; exact Encode4.e4_49
  case sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
    cases h; exact Encode4.e4_50
  case sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =>
    cases h; exact Encode4.e4_51
  case sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
    cases h; exact Encode4.e4_52
  case uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =>
    cases h; exact Encode4.e4_53
  case uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
    cases h; exact Encode4.e4_54
  case uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =>
    cases h; exact Encode4.e4_55
  case uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
    cases h; exact Encode4.e4_56
  case sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd =>
    cases h; exact Encode4.e4_57
  case sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd =>
    cases h; exact Encode4.e4_58
  case sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd =>
    cases h; exact Encode4.e4_59
  case sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd =>
    cases h; exact Encode4.e4_60
  case sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd => cases h; exact Encode4.e4_61
  case sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd => cases h; exact Encode4.e4_62
  case sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd => cases h; exact Encode4.e4_63
  case sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd => cases h; exact Encode4.e4_64
  case uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd => cases h; exact Encode4.e4_65
  case uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd => cases h; exact Encode4.e4_66
  case sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd =>
    cases h; exact Encode4.e4_67
  case sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd =>
    cases h; exact Encode4.e4_68
  case uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd =>
    cases h; exact Encode4.e4_69
  case uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd =>
    cases h; exact Encode4.e4_70
  case sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd =>
    cases h; exact Encode4.e4_71
  case sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd =>
    cases h; exact Encode4.e4_72
  case uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd =>
    cases h; exact Encode4.e4_73
  case uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd =>
    cases h; exact Encode4.e4_74
  case sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd =>
    cases h; exact Encode4.e4_75
  case sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd =>
    cases h; exact Encode4.e4_76
  case srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding =>
    cases h; exact Encode4.e4_77
  case urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding =>
    cases h; exact Encode4.e4_78
  case sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd => cases h; exact Encode4.e4_79
  case sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd => cases h; exact Encode4.e4_80
  case srshr_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact Encode4.e4_81
  case srshr_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact Encode4.e4_82
  case srsra_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact Encode4.e4_83
  case srsra_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact Encode4.e4_84
  case sshr_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact Encode4.e4_85
  case sshr_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact Encode4.e4_86
  case ssra_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact Encode4.e4_87
  case ssra_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact Encode4.e4_88
  case urshr_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact Encode4.e4_89
  case urshr_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact Encode4.e4_90
  case ursra_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact Encode4.e4_91
  case ursra_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact Encode4.e4_92
  case ushr_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact Encode4.e4_93
  case ushr_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact Encode4.e4_94
  case usra_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact Encode4.e4_95
  case usra_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact Encode4.e4_96
  case sshll_advsimd_aarch64_instrs_vector_shift_left_long => cases h; exact Encode4.e4_97
  case ushll_advsimd_aarch64_instrs_vector_shift_left_long => cases h; exact Encode4.e4_98
  case st64b_aarch64_instrs_memory_atomicops_st_acc_st64b => cases h; exact Encode4.e4_99
  case st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv => cases h; exact Encode4.e4_100
  case st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0 => cases h; exact Encode4.e4_101
  case subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress =>
    cases h; exact Encode4.e4_102
  case subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags =>
    cases h; exact Encode4.e4_103
  case sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp =>
    cases h; exact Encode4.e4_104
  case usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp =>
    cases h; exact Encode4.e4_105
  case suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd =>
    cases h; exact Encode4.e4_106
  case suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd =>
    cases h; exact Encode4.e4_107
  case usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd =>
    cases h; exact Encode4.e4_108
  case usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd =>
    cases h; exact Encode4.e4_109
  case svc_aarch64_instrs_system_exceptions_runtime_svc => cases h; exact Encode4.e4_110
  case swp_aarch64_instrs_memory_atomicops_swp => cases h; exact Encode4.e4_111
  case swpb_aarch64_instrs_memory_atomicops_swp => cases h; exact Encode4.e4_112
  case swph_aarch64_instrs_memory_atomicops_swp => cases h; exact Encode4.e4_113
  case swpp_aarch64_instrs_memory_atomicops_swp_128 => cases h; exact Encode4.e4_114
  case tbl_advsimd_aarch64_instrs_vector_transfer_vector_table => cases h; exact Encode4.e4_115
  case tbx_advsimd_aarch64_instrs_vector_transfer_vector_table => cases h; exact Encode4.e4_116
  case tbnz_aarch64_instrs_branch_conditional_test => cases h; exact Encode4.e4_117
  case tbz_aarch64_instrs_branch_conditional_test => cases h; exact Encode4.e4_118
  case trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose =>
    cases h; exact Encode4.e4_119
  case trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose =>
    cases h; exact Encode4.e4_120
  case udf_perm_undef_aarch64_instrs_udf => cases h; exact Encode4.e4_121
  case umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg => cases h; exact Encode4.e4_122
  case umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg => cases h; exact Encode4.e4_123
  case umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned =>
    cases h; exact Encode4.e4_124
  case urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int =>
    cases h; exact Encode4.e4_125
  case ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int =>
    cases h; exact Encode4.e4_126
  case uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip =>
    cases h; exact Encode4.e4_127
  case uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip =>
    cases h; exact Encode4.e4_128
  case xaflag_aarch64_instrs_integer_flags_xaflag => cases h; exact Encode4.e4_129
  case xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar => cases h; exact Encode4.e4_130
  case xpac_aarch64_instrs_integer_pac_strip_dp_1src => cases h; exact Encode4.e4_131
  case xpac_aarch64_instrs_integer_pac_strip_hint => cases h; exact Encode4.e4_132
  case xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat =>
    cases h; exact Encode4.e4_133
  case zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip =>
    cases h; exact Encode4.e4_134
  case zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip =>
    cases h; exact Encode4.e4_135
  case smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla =>
    cases h; exact Encode4.e4_136
  case ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla =>
    cases h; exact Encode4.e4_137
  case usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla =>
    cases h; exact Encode4.e4_138
  case usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot =>
    cases h; exact Encode4.e4_139
  case CNTD_R_S__ => cases h; exact Encode4.e4_140
  case fadd_float_aarch64_instrs_float_arithmetic_add_sub => cases h; exact Encode4.e4_141
  case fdiv_float_aarch64_instrs_float_arithmetic_div => cases h; exact Encode4.e4_142
  case fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub => cases h; exact Encode4.e4_143
  case fmax_float_aarch64_instrs_float_arithmetic_max_min => cases h; exact Encode4.e4_144
  case fmaxnm_float_aarch64_instrs_float_arithmetic_max_min => cases h; exact Encode4.e4_145
  case fmin_float_aarch64_instrs_float_arithmetic_max_min => cases h; exact Encode4.e4_146
  case fminnm_float_aarch64_instrs_float_arithmetic_max_min => cases h; exact Encode4.e4_147
  case fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub => cases h; exact Encode4.e4_148
  case fmul_float_aarch64_instrs_float_arithmetic_mul_product => cases h; exact Encode4.e4_149
  case fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub => cases h; exact Encode4.e4_150
  case fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub => cases h; exact Encode4.e4_151
  case fnmul_float_aarch64_instrs_float_arithmetic_mul_product => cases h; exact Encode4.e4_152
  case fsub_float_aarch64_instrs_float_arithmetic_add_sub => cases h; exact Encode4.e4_153
  all_goals cases h

public theorem encode_mask (f : Form) (d : FormData f) (h : Export.data f = some d) :
    ∀ x, d.encode x &&& f.mask = f.value :=
  (encValid f d h).encode_mask

public theorem encode_inj (f : Form) (d : FormData f) (h : Export.data f = some d) :
    Function.Injective d.encode :=
  (encValid f d h).encode_inj

public theorem encode_onto (f : Form) (d : FormData f) (h : Export.data f = some d) :
    ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) → ∃ x, d.encode x = w :=
  (encValid f d h).encode_onto

end IsaWitness.Forms.Export
