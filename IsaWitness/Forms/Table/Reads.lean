/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.Data
import IsaWitness.Forms.Table.ReadsExec
import IsaWitness.Forms.Table.ReadsScalarFP
import IsaWitness.Forms.Table.ReadsLdst
import IsaWitness.Forms.Table.ReadsMisc

/-!
# IsaWitness.Forms.Table.Reads: `reads_ok` for all 774 forms (D909)
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export
open IsaWitness.Std IsaWitness.Forms.Table

public theorem reads_ok (f : Form) (d : FormData f) (h : Export.data f = some d) :
    d.AllProgs (·.Reads d.reads) := by
  cases f
  case abs_aarch64_instrs_integer_arithmetic_unary_abs => cases h; exact ReadsExec.re_76
  case abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd =>
    cases h; exact ReadsExec.re_408
  case abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd =>
    cases h; exact ReadsExec.re_300
  case neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd =>
    cases h; exact ReadsExec.re_360
  case neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd =>
    cases h; exact ReadsExec.re_432
  case adc_aarch64_instrs_integer_arithmetic_add_sub_carry => cases h; exact ReadsExec.re_1
  case adcs_aarch64_instrs_integer_arithmetic_add_sub_carry => cases h; exact ReadsExec.re_0
  case sbc_aarch64_instrs_integer_arithmetic_add_sub_carry => cases h; exact ReadsExec.re_3
  case sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry => cases h; exact ReadsExec.re_2
  case add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd =>
    cases h; exact ReadsExec.re_336
  case add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd =>
    cases h; exact ReadsExec.re_401
  case sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd =>
    cases h; exact ReadsExec.re_267
  case sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd =>
    cases h; exact ReadsExec.re_407
  case add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg =>
    cases h; exact ReadsExec.re_12
  case adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg =>
    cases h; exact ReadsExec.re_13
  case sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg =>
    cases h; exact ReadsExec.re_14
  case subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg =>
    cases h; exact ReadsExec.re_15
  case add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate =>
    cases h; exact ReadsExec.re_9
  case adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate =>
    cases h; exact ReadsExec.re_10
  case sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate =>
    cases h; exact ReadsExec.re_8
  case subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate =>
    cases h; exact ReadsExec.re_11
  case add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg =>
    cases h; exact ReadsExec.re_7
  case adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg =>
    cases h; exact ReadsExec.re_6
  case sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg =>
    cases h; exact ReadsExec.re_4
  case subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg =>
    cases h; exact ReadsExec.re_5
  case addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow =>
    cases h; exact ReadsExec.re_296
  case raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow =>
    cases h; exact ReadsExec.re_416
  case rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow =>
    cases h; exact ReadsExec.re_292
  case subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow =>
    cases h; exact ReadsExec.re_275
  case addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair =>
    cases h; exact ReadsExec.re_286
  case addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd => cases h; exact ReadsExec.re_347
  case addv_advsimd_aarch64_instrs_vector_reduce_add_simd => cases h; exact ReadsExec.re_390
  case adr_aarch64_instrs_integer_arithmetic_address_pc_rel => cases h; exact ReadsExec.re_17
  case adrp_aarch64_instrs_integer_arithmetic_address_pc_rel => cases h; exact ReadsExec.re_16
  case aesd_advsimd_aarch64_instrs_vector_crypto_aes_round => cases h; exact ReadsExec.re_49
  case aese_advsimd_aarch64_instrs_vector_crypto_aes_round => cases h; exact ReadsExec.re_55
  case aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix => cases h; exact ReadsExec.re_56
  case aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix => cases h; exact ReadsExec.re_43
  case and_log_imm_aarch64_instrs_integer_logical_immediate => cases h; exact ReadsExec.re_140
  case ands_log_imm_aarch64_instrs_integer_logical_immediate => cases h; exact ReadsExec.re_142
  case eor_log_imm_aarch64_instrs_integer_logical_immediate => cases h; exact ReadsExec.re_139
  case orr_log_imm_aarch64_instrs_integer_logical_immediate => cases h; exact ReadsExec.re_141
  case and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr =>
    cases h; exact ReadsExec.re_472
  case bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr =>
    cases h; exact ReadsExec.re_467
  case orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr =>
    cases h; exact ReadsExec.re_468
  case orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr =>
    cases h; exact ReadsExec.re_471
  case and_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact ReadsExec.re_148
  case ands_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact ReadsExec.re_145
  case bic_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact ReadsExec.re_147
  case bics_aarch64_instrs_integer_logical_shiftedreg => cases h; exact ReadsExec.re_146
  case eon_aarch64_instrs_integer_logical_shiftedreg => cases h; exact ReadsExec.re_144
  case eor_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact ReadsExec.re_149
  case orn_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact ReadsExec.re_143
  case orr_log_shift_aarch64_instrs_integer_logical_shiftedreg => cases h; exact ReadsExec.re_150
  case asrv_aarch64_instrs_integer_shift_variable => cases h; exact ReadsExec.re_251
  case lslv_aarch64_instrs_integer_shift_variable => cases h; exact ReadsExec.re_253
  case lsrv_aarch64_instrs_integer_shift_variable => cases h; exact ReadsExec.re_252
  case rorv_aarch64_instrs_integer_shift_variable => cases h; exact ReadsExec.re_254
  case autda_aarch64_instrs_integer_pac_autda_dp_1src => cases h; exact ReadsMisc.rm_14
  case autdb_aarch64_instrs_integer_pac_autdb_dp_1src => cases h; exact ReadsMisc.rm_15
  case autia_aarch64_instrs_integer_pac_autia_dp_1src => cases h; exact ReadsMisc.rm_12
  case autia_aarch64_instrs_integer_pac_autia_hint => cases h; exact ReadsMisc.rm_30
  case autib_aarch64_instrs_integer_pac_autib_dp_1src => cases h; exact ReadsMisc.rm_18
  case autib_aarch64_instrs_integer_pac_autib_hint => cases h; exact ReadsMisc.rm_25
  case axflag_aarch64_instrs_integer_flags_axflag => cases h; exact ReadsExec.re_86
  case b_uncond_aarch64_instrs_branch_unconditional_immediate => cases h; exact ReadsExec.re_21
  case bl_aarch64_instrs_branch_unconditional_immediate => cases h; exact ReadsExec.re_22
  case b_cond_aarch64_instrs_branch_conditional_cond => cases h; exact ReadsExec.re_27
  case bc_cond_aarch64_instrs_branch_conditional_hinted => cases h; exact ReadsMisc.rm_7
  case bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax => cases h; exact ReadsExec.re_63
  case bfm_aarch64_instrs_integer_bitfield => cases h; exact ReadsExec.re_18
  case sbfm_aarch64_instrs_integer_bitfield => cases h; exact ReadsExec.re_19
  case ubfm_aarch64_instrs_integer_bitfield => cases h; exact ReadsExec.re_20
  case bic_advsimd_imm_aarch64_instrs_vector_logical => cases h; exact ReadsExec.re_461
  case movi_advsimd_aarch64_instrs_vector_logical => cases h; exact ReadsExec.re_462
  case mvni_advsimd_aarch64_instrs_vector_logical => cases h; exact ReadsExec.re_466
  case orr_advsimd_imm_aarch64_instrs_vector_logical => cases h; exact ReadsExec.re_473
  case bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor =>
    cases h; exact ReadsExec.re_469
  case bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor =>
    cases h; exact ReadsExec.re_470
  case bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor =>
    cases h; exact ReadsExec.re_463
  case eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor =>
    cases h; exact ReadsExec.re_465
  case blr_aarch64_instrs_branch_unconditional_register => cases h; exact ReadsExec.re_30
  case blra_aarch64_instrs_branch_unconditional_register => cases h; exact ReadsMisc.rm_2
  case br_aarch64_instrs_branch_unconditional_register => cases h; exact ReadsExec.re_25
  case bra_aarch64_instrs_branch_unconditional_register => cases h; exact ReadsMisc.rm_5
  case ret_aarch64_instrs_branch_unconditional_register => cases h; exact ReadsExec.re_28
  case reta_aarch64_instrs_branch_unconditional_register => cases h; exact ReadsMisc.rm_1
  case brk_aarch64_instrs_system_exceptions_debug_breakpoint => cases h; exact ReadsMisc.rm_27
  case bti_aarch64_instrs_system_hints => cases h; exact ReadsMisc.rm_6
  case chkfeat_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_244
  case clrbhb_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_247
  case csdb_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_246
  case dgh_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_236
  case esb_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_235
  case gcsb_aarch64_instrs_system_hints => cases h; exact ReadsMisc.rm_4
  case hint_aarch64_instrs_system_hints => cases h; exact ReadsMisc.rm_31
  case nop_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_245
  case psb_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_232
  case sev_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_231
  case sevl_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_237
  case tsb_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_238
  case wfe_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_230
  case wfi_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_243
  case yield_aarch64_instrs_system_hints => cases h; exact ReadsExec.re_240
  case cas_aarch64_instrs_memory_atomicops_cas_single => cases h; exact ReadsExec.re_99
  case casb_aarch64_instrs_memory_atomicops_cas_single => cases h; exact ReadsExec.re_135
  case cash_aarch64_instrs_memory_atomicops_cas_single => cases h; exact ReadsExec.re_96
  case cbnz_aarch64_instrs_branch_conditional_compare => cases h; exact ReadsExec.re_24
  case cbz_aarch64_instrs_branch_conditional_compare => cases h; exact ReadsExec.re_26
  case ccmn_reg_aarch64_instrs_integer_conditional_compare_register =>
    cases h; exact ReadsExec.re_38
  case ccmp_reg_aarch64_instrs_integer_conditional_compare_register =>
    cases h; exact ReadsExec.re_31
  case ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate =>
    cases h; exact ReadsExec.re_32
  case ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate =>
    cases h; exact ReadsExec.re_37
  case cfinv_aarch64_instrs_integer_flags_cfinv => cases h; exact ReadsExec.re_83
  case cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz => cases h; exact ReadsExec.re_326
  case clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz => cases h; exact ReadsExec.re_272
  case cls_int_aarch64_instrs_integer_arithmetic_cnt => cases h; exact ReadsExec.re_89
  case clz_int_aarch64_instrs_integer_arithmetic_cnt => cases h; exact ReadsExec.re_88
  case cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd =>
    cases h; exact ReadsExec.re_366
  case cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd =>
    cases h; exact ReadsExec.re_438
  case cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd =>
    cases h; exact ReadsExec.re_397
  case cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd =>
    cases h; exact ReadsExec.re_311
  case cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd =>
    cases h; exact ReadsExec.re_308
  case cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd =>
    cases h; exact ReadsExec.re_443
  case cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd =>
    cases h; exact ReadsExec.re_450
  case cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd =>
    cases h; exact ReadsExec.re_381
  case cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd =>
    cases h; exact ReadsExec.re_426
  case cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd =>
    cases h; exact ReadsExec.re_331
  case cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd =>
    cases h; exact ReadsExec.re_333
  case cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd =>
    cases h; exact ReadsExec.re_406
  case cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd =>
    cases h; exact ReadsExec.re_353
  case cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd =>
    cases h; exact ReadsExec.re_428
  case cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd =>
    cases h; exact ReadsExec.re_374
  case cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd =>
    cases h; exact ReadsExec.re_414
  case cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd =>
    cases h; exact ReadsExec.re_413
  case cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd =>
    cases h; exact ReadsExec.re_399
  case cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd =>
    cases h; exact ReadsExec.re_298
  case cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd =>
    cases h; exact ReadsExec.re_392
  case cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd =>
    cases h; exact ReadsExec.re_460
  case cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd =>
    cases h; exact ReadsExec.re_421
  case cnt_aarch64_instrs_integer_arithmetic_unary_cnt => cases h; exact ReadsExec.re_77
  case cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt => cases h; exact ReadsExec.re_302
  case crc32_aarch64_instrs_integer_crc => cases h; exact ReadsExec.re_40
  case crc32c_aarch64_instrs_integer_crc => cases h; exact ReadsExec.re_39
  case csel_aarch64_instrs_integer_conditional_select => cases h; exact ReadsExec.re_36
  case csinc_aarch64_instrs_integer_conditional_select => cases h; exact ReadsExec.re_35
  case csinv_aarch64_instrs_integer_conditional_select => cases h; exact ReadsExec.re_33
  case csneg_aarch64_instrs_integer_conditional_select => cases h; exact ReadsExec.re_34
  case ctz_aarch64_instrs_integer_arithmetic_unary_ctz => cases h; exact ReadsExec.re_78
  case dmb_aarch64_instrs_system_barriers_dmb => cases h; exact ReadsExec.re_249
  case drps_aarch64_instrs_branch_unconditional_dret => cases h; exact ReadsMisc.rm_8
  case dsb_aarch64_instrs_system_barriers_dsb => cases h; exact ReadsExec.re_248
  case dsb_aarch64_instrs_system_barriers_dsb_nxs => cases h; exact ReadsMisc.rm_32
  case dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd =>
    cases h; exact ReadsExec.re_487
  case dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd =>
    cases h; exact ReadsExec.re_489
  case dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup => cases h; exact ReadsExec.re_486
  case eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3 => cases h; exact ReadsExec.re_60
  case eret_aarch64_instrs_branch_unconditional_eret => cases h; exact ReadsMisc.rm_3
  case ereta_aarch64_instrs_branch_unconditional_eret => cases h; exact ReadsMisc.rm_0
  case ext_advsimd_aarch64_instrs_vector_transfer_vector_extract => cases h; exact ReadsExec.re_479
  case extr_aarch64_instrs_integer_ins_ext_extract_immediate => cases h; exact ReadsExec.re_82
  case fabs_float_aarch64_instrs_float_arithmetic_unary => cases h; exact ReadsScalarFP.rs_12
  case fmov_float_aarch64_instrs_float_arithmetic_unary => cases h; exact ReadsScalarFP.rs_123
  case fneg_float_aarch64_instrs_float_arithmetic_unary => cases h; exact ReadsScalarFP.rs_45
  case fccmp_float_aarch64_instrs_float_compare_cond => cases h; exact ReadsScalarFP.rs_61
  case fccmpe_float_aarch64_instrs_float_compare_cond => cases h; exact ReadsScalarFP.rs_95
  case fcmp_float_aarch64_instrs_float_compare_uncond => cases h; exact ReadsScalarFP.rs_53
  case fcmpe_float_aarch64_instrs_float_compare_uncond => cases h; exact ReadsScalarFP.rs_102
  case fcsel_float_aarch64_instrs_float_move_fp_select => cases h; exact ReadsScalarFP.rs_43
  case fcvt_float_aarch64_instrs_float_convert_fp => cases h; exact ReadsScalarFP.rs_88
  case fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd =>
    cases h; exact ReadsScalarFP.rs_75
  case fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd =>
    cases h; exact ReadsScalarFP.rs_113
  case fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd =>
    cases h; exact ReadsScalarFP.rs_50
  case fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd =>
    cases h; exact ReadsScalarFP.rs_72
  case fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd =>
    cases h; exact ReadsScalarFP.rs_89
  case fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd =>
    cases h; exact ReadsScalarFP.rs_17
  case fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd =>
    cases h; exact ReadsScalarFP.rs_100
  case fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd =>
    cases h; exact ReadsScalarFP.rs_52
  case fcvtas_float_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_60
  case fcvtau_float_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_55
  case fcvtms_float_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_59
  case fcvtmu_float_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_63
  case fcvtns_float_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_81
  case fcvtnu_float_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_6
  case fcvtps_float_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_77
  case fcvtpu_float_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_83
  case fcvtzs_float_int_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_32
  case fcvtzu_float_int_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_31
  case fjcvtzs_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_33
  case fmov_float_gen_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_9
  case scvtf_float_int_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_69
  case ucvtf_float_int_aarch64_instrs_float_convert_int => cases h; exact ReadsScalarFP.rs_97
  case fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen =>
    cases h; exact ReadsScalarFP.rs_74
  case fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_37
  case fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_44
  case fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_14
  case fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_103
  case fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_64
  case fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_119
  case fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_49
  case fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_54
  case fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_56
  case fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_22
  case fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_78
  case fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_26
  case fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_116
  case fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_24
  case fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_109
  case fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_114
  case fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_73
  case fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_115
  case fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_41
  case fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_15
  case fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_70
  case fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_1
  case fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_36
  case fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_16
  case fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_28
  case fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_27
  case fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_47
  case fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_101
  case fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_10
  case fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd =>
    cases h; exact ReadsScalarFP.rs_112
  case fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_25
  case fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd =>
    cases h; exact ReadsScalarFP.rs_90
  case fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow =>
    cases h; exact ReadsScalarFP.rs_38
  case fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd =>
    cases h; exact ReadsScalarFP.rs_76
  case fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd =>
    cases h; exact ReadsScalarFP.rs_80
  case fcvtzs_float_fix_aarch64_instrs_float_convert_fix => cases h; exact ReadsScalarFP.rs_29
  case fcvtzu_float_fix_aarch64_instrs_float_convert_fix => cases h; exact ReadsScalarFP.rs_58
  case scvtf_float_fix_aarch64_instrs_float_convert_fix => cases h; exact ReadsScalarFP.rs_82
  case ucvtf_float_fix_aarch64_instrs_float_convert_fix => cases h; exact ReadsScalarFP.rs_4
  case fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd =>
    cases h; exact ReadsScalarFP.rs_11
  case fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd =>
    cases h; exact ReadsScalarFP.rs_96
  case fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd =>
    cases h; exact ReadsScalarFP.rs_121
  case fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd =>
    cases h; exact ReadsScalarFP.rs_7
  case fmov_advsimd_aarch64_instrs_vector_fp16_movi => cases h; exact ReadsMisc.rm_55
  case fmov_advsimd_aarch64_instrs_vector_logical => cases h; exact ReadsMisc.rm_54
  case fmov_float_imm_aarch64_instrs_float_move_fp_imm => cases h; exact ReadsScalarFP.rs_104
  case frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 =>
    cases h; exact ReadsScalarFP.rs_68
  case frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 =>
    cases h; exact ReadsScalarFP.rs_57
  case frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 =>
    cases h; exact ReadsScalarFP.rs_0
  case frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 =>
    cases h; exact ReadsScalarFP.rs_124
  case frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 =>
    cases h; exact ReadsScalarFP.rs_21
  case frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 =>
    cases h; exact ReadsScalarFP.rs_13
  case frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 =>
    cases h; exact ReadsScalarFP.rs_85
  case frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 =>
    cases h; exact ReadsScalarFP.rs_93
  case frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact ReadsScalarFP.rs_118
  case frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact ReadsScalarFP.rs_2
  case frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact ReadsScalarFP.rs_94
  case frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact ReadsScalarFP.rs_107
  case frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact ReadsScalarFP.rs_86
  case frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact ReadsScalarFP.rs_34
  case frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact ReadsScalarFP.rs_62
  case frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact ReadsScalarFP.rs_84
  case frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact ReadsScalarFP.rs_91
  case frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact ReadsScalarFP.rs_20
  case frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact ReadsScalarFP.rs_87
  case frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact ReadsScalarFP.rs_65
  case frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round =>
    cases h; exact ReadsScalarFP.rs_19
  case frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round =>
    cases h; exact ReadsScalarFP.rs_120
  case frinta_float_aarch64_instrs_float_arithmetic_round_frint =>
    cases h; exact ReadsScalarFP.rs_117
  case frinti_float_aarch64_instrs_float_arithmetic_round_frint =>
    cases h; exact ReadsScalarFP.rs_42
  case frintm_float_aarch64_instrs_float_arithmetic_round_frint =>
    cases h; exact ReadsScalarFP.rs_79
  case frintn_float_aarch64_instrs_float_arithmetic_round_frint =>
    cases h; exact ReadsScalarFP.rs_92
  case frintp_float_aarch64_instrs_float_arithmetic_round_frint =>
    cases h; exact ReadsScalarFP.rs_46
  case frintx_float_aarch64_instrs_float_arithmetic_round_frint =>
    cases h; exact ReadsScalarFP.rs_98
  case frintz_float_aarch64_instrs_float_arithmetic_round_frint =>
    cases h; exact ReadsScalarFP.rs_111
  case hlt_aarch64_instrs_system_exceptions_debug_halt => cases h; exact ReadsMisc.rm_29
  case hvc_aarch64_instrs_system_exceptions_runtime_hvc => cases h; exact ReadsExec.re_234
  case ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert =>
    cases h; exact ReadsExec.re_485
  case ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert =>
    cases h; exact ReadsExec.re_481
  case isb_aarch64_instrs_system_barriers_isb => cases h; exact ReadsExec.re_233
  case ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_203
  case ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact ReadsExec.re_224
  case ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_202
  case ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc => cases h; exact ReadsExec.re_201
  case ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_212
  case ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact ReadsExec.re_195
  case ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_204
  case ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc => cases h; exact ReadsExec.re_194
  case ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_196
  case ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact ReadsExec.re_227
  case ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_223
  case ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc => cases h; exact ReadsExec.re_206
  case ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_215
  case ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact ReadsExec.re_205
  case ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_207
  case ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc => cases h; exact ReadsExec.re_193
  case st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_189
  case st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact ReadsExec.re_210
  case st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_217
  case st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact ReadsExec.re_200
  case st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_199
  case st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact ReadsExec.re_218
  case st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => cases h; exact ReadsExec.re_208
  case st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc =>
    cases h; exact ReadsExec.re_188
  case ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb =>
    cases h; exact ReadsExec.re_220
  case ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact ReadsExec.re_226
  case ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb =>
    cases h; exact ReadsExec.re_198
  case ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact ReadsExec.re_221
  case ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb =>
    cases h; exact ReadsExec.re_225
  case ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact ReadsExec.re_197
  case ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb =>
    cases h; exact ReadsExec.re_213
  case ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact ReadsExec.re_222
  case st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb =>
    cases h; exact ReadsExec.re_214
  case st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact ReadsExec.re_191
  case st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb =>
    cases h; exact ReadsExec.re_216
  case st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact ReadsExec.re_190
  case st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb =>
    cases h; exact ReadsExec.re_192
  case st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact ReadsExec.re_209
  case st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb =>
    cases h; exact ReadsExec.re_219
  case st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc =>
    cases h; exact ReadsExec.re_211
  case ld64b_aarch64_instrs_memory_atomicops_ld_acc => cases h; exact ReadsLdst.rl_87
  case ldadd_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_101
  case ldaddb_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_17
  case ldaddh_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_35
  case ldclr_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_70
  case ldclrb_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_65
  case ldclrh_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_23
  case ldeor_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_57
  case ldeorb_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_71
  case ldeorh_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_45
  case ldset_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_18
  case ldsetb_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_80
  case ldseth_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_40
  case ldsmax_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_42
  case ldsmaxb_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_63
  case ldsmaxh_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_76
  case ldsmin_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_44
  case ldsminb_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_62
  case ldsminh_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_24
  case ldumax_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_31
  case ldumaxb_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_33
  case ldumaxh_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_1
  case ldumin_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_60
  case lduminb_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_77
  case lduminh_aarch64_instrs_memory_atomicops_ld => cases h; exact ReadsLdst.rl_10
  case ldapr_aarch64_instrs_memory_ordered_rcpc => cases h; exact ReadsExec.re_98
  case ldapr_aarch64_instrs_memory_ordered_rcpc_writeback => cases h; exact ReadsLdst.rl_54
  case ldaprb_aarch64_instrs_memory_ordered_rcpc => cases h; exact ReadsExec.re_132
  case ldaprh_aarch64_instrs_memory_ordered_rcpc => cases h; exact ReadsExec.re_91
  case ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_111
  case ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_129
  case ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_134
  case ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_121
  case ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_118
  case ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_103
  case stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_136
  case stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_127
  case stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl =>
    cases h; exact ReadsExec.re_106
  case ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered =>
    cases h; exact ReadsExec.re_179
  case stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered =>
    cases h; exact ReadsExec.re_178
  case ldar_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_90
  case ldarb_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_100
  case ldarh_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_97
  case ldlar_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_101
  case ldlarb_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_125
  case ldlarh_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_117
  case stllr_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_123
  case stllrb_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_137
  case stllrh_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_120
  case stlr_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_130
  case stlr_aarch64_instrs_memory_ordered_writeback => cases h; exact ReadsLdst.rl_41
  case stlrb_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_108
  case stlrh_aarch64_instrs_memory_ordered => cases h; exact ReadsExec.re_138
  case ldaxp_aarch64_instrs_memory_exclusive_pair => cases h; exact ReadsLdst.rl_32
  case ldxp_aarch64_instrs_memory_exclusive_pair => cases h; exact ReadsLdst.rl_8
  case stlxp_aarch64_instrs_memory_exclusive_pair => cases h; exact ReadsLdst.rl_75
  case stxp_aarch64_instrs_memory_exclusive_pair => cases h; exact ReadsLdst.rl_52
  case ldaxr_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsExec.re_115
  case ldaxrb_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsExec.re_122
  case ldaxrh_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsExec.re_107
  case ldxr_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsExec.re_114
  case ldxrb_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsExec.re_94
  case ldxrh_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsExec.re_113
  case stlxr_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsLdst.rl_55
  case stlxrb_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsLdst.rl_37
  case stlxrh_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsLdst.rl_27
  case stxr_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsLdst.rl_56
  case stxrb_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsLdst.rl_49
  case stxrh_aarch64_instrs_memory_exclusive_single => cases h; exact ReadsLdst.rl_9
  case ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp => cases h; exact ReadsLdst.rl_91
  case ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc => cases h; exact ReadsLdst.rl_22
  case stnp_gen_aarch64_instrs_memory_pair_general_no_alloc => cases h; exact ReadsLdst.rl_6
  case ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc => cases h; exact ReadsMisc.rm_22
  case stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc => cases h; exact ReadsExec.re_182
  case ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx => cases h; exact ReadsMisc.rm_19
  case ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx => cases h; exact ReadsMisc.rm_21
  case ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset => cases h; exact ReadsMisc.rm_20
  case stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx => cases h; exact ReadsExec.re_180
  case stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx => cases h; exact ReadsExec.re_181
  case stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset => cases h; exact ReadsExec.re_183
  case ldp_gen_aarch64_instrs_memory_pair_general_post_idx => cases h; exact ReadsLdst.rl_82
  case ldp_gen_aarch64_instrs_memory_pair_general_pre_idx => cases h; exact ReadsLdst.rl_74
  case ldp_gen_aarch64_instrs_memory_pair_general_offset => cases h; exact ReadsLdst.rl_12
  case ldpsw_aarch64_instrs_memory_pair_general_post_idx => cases h; exact ReadsLdst.rl_92
  case ldpsw_aarch64_instrs_memory_pair_general_pre_idx => cases h; exact ReadsLdst.rl_97
  case ldpsw_aarch64_instrs_memory_pair_general_offset => cases h; exact ReadsLdst.rl_53
  case stp_gen_aarch64_instrs_memory_pair_general_post_idx => cases h; exact ReadsLdst.rl_19
  case stp_gen_aarch64_instrs_memory_pair_general_pre_idx => cases h; exact ReadsLdst.rl_15
  case stp_gen_aarch64_instrs_memory_pair_general_offset => cases h; exact ReadsLdst.rl_29
  case ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx =>
    cases h; exact ReadsExec.re_174
  case ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx =>
    cases h; exact ReadsExec.re_173
  case ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned =>
    cases h; exact ReadsExec.re_186
  case str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx =>
    cases h; exact ReadsExec.re_175
  case str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx =>
    cases h; exact ReadsExec.re_172
  case str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned =>
    cases h; exact ReadsExec.re_187
  case ldr_lit_gen_aarch64_instrs_memory_literal_general => cases h; exact ReadsExec.re_116
  case ldrsw_lit_aarch64_instrs_memory_literal_general => cases h; exact ReadsExec.re_95
  case prfm_lit_aarch64_instrs_memory_literal_general => cases h; exact ReadsExec.re_110
  case ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp => cases h; exact ReadsExec.re_177
  case ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_26
  case ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_25
  case ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_133
  case ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_68
  case ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_83
  case ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_93
  case ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_21
  case ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_88
  case ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_128
  case ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_11
  case ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_64
  case ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_104
  case ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_73
  case ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_36
  case ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_105
  case ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_98
  case ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_84
  case ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_131
  case str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_59
  case str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_96
  case str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_92
  case strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_5
  case strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_39
  case strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_109
  case strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx =>
    cases h; exact ReadsLdst.rl_72
  case strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx =>
    cases h; exact ReadsLdst.rl_89
  case strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsExec.re_102
  case ldr_reg_gen_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_20
  case ldrb_reg_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_51
  case ldrh_reg_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_102
  case ldrsb_reg_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_13
  case ldrsh_reg_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_43
  case ldrsw_reg_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_47
  case prfm_reg_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_95
  case str_reg_gen_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_85
  case strb_reg_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_69
  case strh_reg_aarch64_instrs_memory_single_general_register => cases h; exact ReadsLdst.rl_67
  case ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register =>
    cases h; exact ReadsExec.re_184
  case str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register =>
    cases h; exact ReadsExec.re_185
  case ldra_aarch64_instrs_memory_single_general_immediate_signed_pac =>
    cases h; exact ReadsLdst.rl_61
  case ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp => cases h; exact ReadsLdst.rl_86
  case ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_81
  case ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_38
  case ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_48
  case ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_0
  case ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_58
  case ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_99
  case sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_14
  case sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_94
  case sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv =>
    cases h; exact ReadsLdst.rl_66
  case ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal =>
    cases h; exact ReadsExec.re_171
  case stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal =>
    cases h; exact ReadsExec.re_176
  case ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_79
  case ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_3
  case ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_16
  case ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_7
  case ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_93
  case ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_28
  case prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_30
  case stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_78
  case sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_50
  case sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal =>
    cases h; exact ReadsLdst.rl_46
  case madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub => cases h; exact ReadsExec.re_154
  case msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub => cases h; exact ReadsExec.re_159
  case mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum =>
    cases h; exact ReadsExec.re_415
  case mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum =>
    cases h; exact ReadsExec.re_362
  case mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int =>
    cases h; exact ReadsExec.re_297
  case mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int =>
    cases h; exact ReadsExec.re_266
  case movk_aarch64_instrs_integer_ins_ext_insert_movewide => cases h; exact ReadsExec.re_152
  case movn_aarch64_instrs_integer_ins_ext_insert_movewide => cases h; exact ReadsExec.re_153
  case movz_aarch64_instrs_integer_ins_ext_insert_movewide => cases h; exact ReadsExec.re_151
  case mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product =>
    cases h; exact ReadsExec.re_375
  case pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product =>
    cases h; exact ReadsExec.re_395
  case mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int =>
    cases h; exact ReadsExec.re_379
  case not_advsimd_aarch64_instrs_vector_arithmetic_unary_not => cases h; exact ReadsExec.re_464
  case pacda_aarch64_instrs_integer_pac_pacda_dp_1src => cases h; exact ReadsMisc.rm_13
  case pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src => cases h; exact ReadsMisc.rm_17
  case pacga_aarch64_instrs_integer_pac_pacga_dp_2src => cases h; exact ReadsMisc.rm_9
  case pacia_aarch64_instrs_integer_pac_pacia_dp_1src => cases h; exact ReadsMisc.rm_16
  case pacia_aarch64_instrs_integer_pac_pacia_hint => cases h; exact ReadsMisc.rm_28
  case pacib_aarch64_instrs_integer_pac_pacib_dp_1src => cases h; exact ReadsMisc.rm_10
  case pacib_aarch64_instrs_integer_pac_pacib_hint => cases h; exact ReadsMisc.rm_24
  case pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly =>
    cases h; exact ReadsExec.re_66
  case prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned =>
    cases h; exact ReadsLdst.rl_2
  case rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1 => cases h; exact ReadsExec.re_64
  case rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit => cases h; exact ReadsExec.re_293
  case rbit_int_aarch64_instrs_integer_arithmetic_rbit => cases h; exact ReadsExec.re_164
  case rev_aarch64_instrs_integer_arithmetic_rev => cases h; exact ReadsExec.re_165
  case rev16_int_aarch64_instrs_integer_arithmetic_rev => cases h; exact ReadsExec.re_163
  case rev32_int_aarch64_instrs_integer_arithmetic_rev => cases h; exact ReadsExec.re_162
  case rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => cases h; exact ReadsExec.re_314
  case rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => cases h; exact ReadsExec.re_369
  case rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => cases h; exact ReadsExec.re_312
  case rmif_aarch64_instrs_integer_flags_rmif => cases h; exact ReadsExec.re_87
  case rprfm_reg_aarch64_instrs_memory_single_general_range => cases h; exact ReadsExec.re_124
  case rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical =>
    cases h; exact ReadsMisc.rm_39
  case shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical =>
    cases h; exact ReadsExec.re_278
  case saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff =>
    cases h; exact ReadsExec.re_378
  case sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff =>
    cases h; exact ReadsExec.re_276
  case uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff =>
    cases h; exact ReadsExec.re_287
  case uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff =>
    cases h; exact ReadsExec.re_260
  case sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff =>
    cases h; exact ReadsExec.re_309
  case sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff =>
    cases h; exact ReadsExec.re_402
  case uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff =>
    cases h; exact ReadsExec.re_393
  case uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff =>
    cases h; exact ReadsExec.re_284
  case sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise =>
    cases h; exact ReadsExec.re_273
  case saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise =>
    cases h; exact ReadsExec.re_420
  case uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise =>
    cases h; exact ReadsExec.re_265
  case uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise =>
    cases h; exact ReadsExec.re_389
  case saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long =>
    cases h; exact ReadsExec.re_262
  case ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long =>
    cases h; exact ReadsExec.re_419
  case uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long =>
    cases h; exact ReadsExec.re_327
  case usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long =>
    cases h; exact ReadsExec.re_391
  case saddlv_advsimd_aarch64_instrs_vector_reduce_add_long => cases h; exact ReadsExec.re_367
  case uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long => cases h; exact ReadsExec.re_455
  case saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide =>
    cases h; exact ReadsExec.re_337
  case ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide =>
    cases h; exact ReadsExec.re_263
  case uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide =>
    cases h; exact ReadsExec.re_357
  case usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide =>
    cases h; exact ReadsExec.re_348
  case sb_aarch64_instrs_system_barriers_sb => cases h; exact ReadsExec.re_242
  case scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd =>
    cases h; exact ReadsScalarFP.rs_71
  case scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd =>
    cases h; exact ReadsScalarFP.rs_30
  case ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd =>
    cases h; exact ReadsScalarFP.rs_48
  case ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd =>
    cases h; exact ReadsScalarFP.rs_3
  case scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd =>
    cases h; exact ReadsScalarFP.rs_18
  case scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd =>
    cases h; exact ReadsScalarFP.rs_110
  case scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd =>
    cases h; exact ReadsScalarFP.rs_67
  case scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd =>
    cases h; exact ReadsScalarFP.rs_106
  case ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd =>
    cases h; exact ReadsScalarFP.rs_108
  case ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd =>
    cases h; exact ReadsScalarFP.rs_39
  case ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd =>
    cases h; exact ReadsScalarFP.rs_8
  case ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd =>
    cases h; exact ReadsScalarFP.rs_105
  case sdiv_aarch64_instrs_integer_arithmetic_div => cases h; exact ReadsExec.re_81
  case udiv_aarch64_instrs_integer_arithmetic_div => cases h; exact ReadsExec.re_80
  case sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp =>
    cases h; exact ReadsMisc.rm_52
  case udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp =>
    cases h; exact ReadsMisc.rm_47
  case sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp =>
    cases h; exact ReadsMisc.rm_37
  case udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp =>
    cases h; exact ReadsMisc.rm_44
  case setf_aarch64_instrs_integer_flags_setf => cases h; exact ReadsExec.re_84
  case sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose =>
    cases h; exact ReadsExec.re_71
  case sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash => cases h; exact ReadsExec.re_46
  case sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority =>
    cases h; exact ReadsExec.re_65
  case sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity =>
    cases h; exact ReadsExec.re_58
  case sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 =>
    cases h; exact ReadsExec.re_62
  case sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 =>
    cases h; exact ReadsExec.re_72
  case sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash =>
    cases h; exact ReadsExec.re_45
  case sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash =>
    cases h; exact ReadsExec.re_57
  case sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 =>
    cases h; exact ReadsExec.re_52
  case sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 =>
    cases h; exact ReadsExec.re_44
  case sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h => cases h; exact ReadsExec.re_69
  case sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2 =>
    cases h; exact ReadsExec.re_47
  case sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0 =>
    cases h; exact ReadsExec.re_53
  case sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1 =>
    cases h; exact ReadsExec.re_59
  case shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating =>
    cases h; exact ReadsExec.re_376
  case uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating =>
    cases h; exact ReadsExec.re_358
  case shl_advsimd_aarch64_instrs_vector_shift_left_sisd => cases h; exact ReadsExec.re_377
  case shl_advsimd_aarch64_instrs_vector_shift_left_simd => cases h; exact ReadsExec.re_334
  case shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift => cases h; exact ReadsExec.re_385
  case shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int =>
    cases h; exact ReadsExec.re_352
  case uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int =>
    cases h; exact ReadsExec.re_349
  case sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd => cases h; exact ReadsExec.re_418
  case sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd => cases h; exact ReadsExec.re_274
  case sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1 =>
    cases h; exact ReadsExec.re_70
  case sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2 =>
    cases h; exact ReadsExec.re_41
  case sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1 => cases h; exact ReadsExec.re_54
  case sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a => cases h; exact ReadsExec.re_61
  case sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b => cases h; exact ReadsExec.re_50
  case sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a => cases h; exact ReadsExec.re_67
  case sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b => cases h; exact ReadsExec.re_51
  case sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc => cases h; exact ReadsExec.re_68
  case sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey => cases h; exact ReadsExec.re_42
  case smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 =>
    cases h; exact ReadsExec.re_156
  case smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 =>
    cases h; exact ReadsExec.re_161
  case umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 =>
    cases h; exact ReadsExec.re_155
  case umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 =>
    cases h; exact ReadsExec.re_160
  case smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg => cases h; exact ReadsExec.re_74
  case smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single =>
    cases h; exact ReadsExec.re_279
  case smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single =>
    cases h; exact ReadsExec.re_268
  case umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single =>
    cases h; exact ReadsExec.re_380
  case umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single =>
    cases h; exact ReadsExec.re_277
  case smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair =>
    cases h; exact ReadsExec.re_384
  case sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair =>
    cases h; exact ReadsExec.re_431
  case umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair =>
    cases h; exact ReadsExec.re_458
  case uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair =>
    cases h; exact ReadsExec.re_410
  case smaxv_advsimd_aarch64_instrs_vector_reduce_int_max => cases h; exact ReadsExec.re_330
  case sminv_advsimd_aarch64_instrs_vector_reduce_int_max => cases h; exact ReadsExec.re_364
  case umaxv_advsimd_aarch64_instrs_vector_reduce_int_max => cases h; exact ReadsExec.re_270
  case uminv_advsimd_aarch64_instrs_vector_reduce_int_max => cases h; exact ReadsExec.re_405
  case smc_aarch64_instrs_system_exceptions_runtime_smc => cases h; exact ReadsExec.re_239
  case smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg => cases h; exact ReadsExec.re_75
  case smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum =>
    cases h; exact ReadsExec.re_340
  case smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum =>
    cases h; exact ReadsExec.re_290
  case umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum =>
    cases h; exact ReadsExec.re_459
  case umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum =>
    cases h; exact ReadsExec.re_403
  case smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long =>
    cases h; exact ReadsExec.re_282
  case smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long =>
    cases h; exact ReadsExec.re_305
  case umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long =>
    cases h; exact ReadsExec.re_307
  case umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long =>
    cases h; exact ReadsExec.re_264
  case smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed =>
    cases h; exact ReadsExec.re_484
  case smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi =>
    cases h; exact ReadsExec.re_158
  case umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi =>
    cases h; exact ReadsExec.re_157
  case smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product =>
    cases h; exact ReadsExec.re_342
  case umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product =>
    cases h; exact ReadsExec.re_452
  case smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long =>
    cases h; exact ReadsExec.re_371
  case umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long =>
    cases h; exact ReadsExec.re_444
  case sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd =>
    cases h; exact ReadsExec.re_343
  case sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd =>
    cases h; exact ReadsExec.re_281
  case sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd =>
    cases h; exact ReadsExec.re_439
  case sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd =>
    cases h; exact ReadsExec.re_324
  case sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd =>
    cases h; exact ReadsExec.re_341
  case sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd =>
    cases h; exact ReadsExec.re_319
  case uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd =>
    cases h; exact ReadsExec.re_323
  case uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd =>
    cases h; exact ReadsExec.re_387
  case sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd =>
    cases h; exact ReadsExec.re_394
  case sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd =>
    cases h; exact ReadsExec.re_449
  case sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd =>
    cases h; exact ReadsExec.re_332
  case sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd =>
    cases h; exact ReadsExec.re_430
  case sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd =>
    cases h; exact ReadsExec.re_433
  case sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd =>
    cases h; exact ReadsExec.re_325
  case sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd =>
    cases h; exact ReadsExec.re_372
  case sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd =>
    cases h; exact ReadsExec.re_356
  case sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd =>
    cases h; exact ReadsExec.re_303
  case sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd =>
    cases h; exact ReadsExec.re_285
  case sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd =>
    cases h; exact ReadsExec.re_283
  case sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd =>
    cases h; exact ReadsExec.re_368
  case sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd =>
    cases h; exact ReadsExec.re_335
  case sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd =>
    cases h; exact ReadsExec.re_422
  case sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd =>
    cases h; exact ReadsExec.re_404
  case sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd =>
    cases h; exact ReadsExec.re_261
  case sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd =>
    cases h; exact ReadsExec.re_321
  case sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd =>
    cases h; exact ReadsExec.re_445
  case sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd =>
    cases h; exact ReadsExec.re_310
  case sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd =>
    cases h; exact ReadsExec.re_427
  case
    sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    =>
    cases h; exact ReadsExec.re_299
  case
    sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    =>
    cases h; exact ReadsExec.re_280
  case
    sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    =>
    cases h; exact ReadsExec.re_446
  case
    sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    =>
    cases h; exact ReadsExec.re_396
  case sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd =>
    cases h; exact ReadsMisc.rm_40
  case sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd =>
    cases h; exact ReadsMisc.rm_33
  case sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd =>
    cases h; exact ReadsMisc.rm_41
  case sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd =>
    cases h; exact ReadsMisc.rm_46
  case sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact ReadsExec.re_441
  case sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact ReadsExec.re_339
  case sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact ReadsExec.re_437
  case sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact ReadsExec.re_398
  case srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact ReadsExec.re_291
  case srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact ReadsExec.re_411
  case sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact ReadsExec.re_453
  case sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact ReadsExec.re_365
  case uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact ReadsExec.re_417
  case uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact ReadsExec.re_346
  case uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact ReadsExec.re_258
  case uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact ReadsExec.re_322
  case urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact ReadsExec.re_409
  case urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact ReadsExec.re_386
  case ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =>
    cases h; exact ReadsExec.re_388
  case ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =>
    cases h; exact ReadsExec.re_257
  case sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =>
    cases h; exact ReadsExec.re_434
  case sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
    cases h; exact ReadsMisc.rm_35
  case sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =>
    cases h; exact ReadsExec.re_344
  case sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
    cases h; exact ReadsExec.re_256
  case uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =>
    cases h; exact ReadsExec.re_295
  case uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
    cases h; exact ReadsMisc.rm_53
  case uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =>
    cases h; exact ReadsExec.re_301
  case uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =>
    cases h; exact ReadsExec.re_436
  case sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd =>
    cases h; exact ReadsExec.re_383
  case sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd =>
    cases h; exact ReadsMisc.rm_45
  case sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd =>
    cases h; exact ReadsExec.re_345
  case sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd =>
    cases h; exact ReadsExec.re_448
  case sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd => cases h; exact ReadsMisc.rm_48
  case sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd => cases h; exact ReadsMisc.rm_42
  case sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd => cases h; exact ReadsMisc.rm_34
  case sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd => cases h; exact ReadsMisc.rm_51
  case uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd => cases h; exact ReadsMisc.rm_38
  case uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd => cases h; exact ReadsMisc.rm_49
  case sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd =>
    cases h; exact ReadsExec.re_447
  case sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd =>
    cases h; exact ReadsExec.re_423
  case uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd =>
    cases h; exact ReadsExec.re_294
  case uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd =>
    cases h; exact ReadsExec.re_440
  case sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd =>
    cases h; exact ReadsExec.re_363
  case sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd =>
    cases h; exact ReadsExec.re_289
  case uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd =>
    cases h; exact ReadsExec.re_271
  case uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd =>
    cases h; exact ReadsExec.re_316
  case sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd =>
    cases h; exact ReadsExec.re_424
  case sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd =>
    cases h; exact ReadsExec.re_400
  case srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding =>
    cases h; exact ReadsExec.re_329
  case urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding =>
    cases h; exact ReadsExec.re_373
  case sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd => cases h; exact ReadsExec.re_318
  case sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd => cases h; exact ReadsExec.re_451
  case srshr_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact ReadsExec.re_456
  case srshr_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact ReadsExec.re_317
  case srsra_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact ReadsExec.re_454
  case srsra_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact ReadsExec.re_320
  case sshr_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact ReadsExec.re_304
  case sshr_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact ReadsExec.re_259
  case ssra_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact ReadsExec.re_429
  case ssra_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact ReadsExec.re_442
  case urshr_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact ReadsExec.re_328
  case urshr_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact ReadsExec.re_370
  case ursra_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact ReadsExec.re_425
  case ursra_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact ReadsExec.re_382
  case ushr_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact ReadsExec.re_269
  case ushr_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact ReadsExec.re_359
  case usra_advsimd_aarch64_instrs_vector_shift_right_sisd => cases h; exact ReadsExec.re_412
  case usra_advsimd_aarch64_instrs_vector_shift_right_simd => cases h; exact ReadsExec.re_315
  case sshll_advsimd_aarch64_instrs_vector_shift_left_long => cases h; exact ReadsExec.re_306
  case ushll_advsimd_aarch64_instrs_vector_shift_left_long => cases h; exact ReadsExec.re_313
  case st64b_aarch64_instrs_memory_atomicops_st_acc_st64b => cases h; exact ReadsLdst.rl_100
  case st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv => cases h; exact ReadsLdst.rl_4
  case st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0 => cases h; exact ReadsLdst.rl_90
  case subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress =>
    cases h; exact ReadsExec.re_229
  case subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags =>
    cases h; exact ReadsExec.re_228
  case sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp =>
    cases h; exact ReadsExec.re_350
  case usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp =>
    cases h; exact ReadsExec.re_255
  case suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd =>
    cases h; exact ReadsExec.re_361
  case suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd =>
    cases h; exact ReadsExec.re_354
  case usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd =>
    cases h; exact ReadsExec.re_338
  case usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd =>
    cases h; exact ReadsExec.re_288
  case svc_aarch64_instrs_system_exceptions_runtime_svc => cases h; exact ReadsExec.re_241
  case swp_aarch64_instrs_memory_atomicops_swp => cases h; exact ReadsExec.re_112
  case swpb_aarch64_instrs_memory_atomicops_swp => cases h; exact ReadsExec.re_126
  case swph_aarch64_instrs_memory_atomicops_swp => cases h; exact ReadsExec.re_119
  case swpp_aarch64_instrs_memory_atomicops_swp_128 => cases h; exact ReadsLdst.rl_34
  case tbl_advsimd_aarch64_instrs_vector_transfer_vector_table => cases h; exact ReadsExec.re_483
  case tbx_advsimd_aarch64_instrs_vector_transfer_vector_table => cases h; exact ReadsExec.re_488
  case tbnz_aarch64_instrs_branch_conditional_test => cases h; exact ReadsExec.re_23
  case tbz_aarch64_instrs_branch_conditional_test => cases h; exact ReadsExec.re_29
  case trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose =>
    cases h; exact ReadsExec.re_476
  case trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose =>
    cases h; exact ReadsExec.re_475
  case udf_perm_undef_aarch64_instrs_udf => cases h; exact ReadsMisc.rm_26
  case umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg => cases h; exact ReadsExec.re_79
  case umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg => cases h; exact ReadsExec.re_73
  case umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned =>
    cases h; exact ReadsExec.re_482
  case urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int =>
    cases h; exact ReadsExec.re_435
  case ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int =>
    cases h; exact ReadsExec.re_351
  case uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip =>
    cases h; exact ReadsExec.re_477
  case uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip =>
    cases h; exact ReadsExec.re_480
  case xaflag_aarch64_instrs_integer_flags_xaflag => cases h; exact ReadsExec.re_85
  case xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar => cases h; exact ReadsExec.re_48
  case xpac_aarch64_instrs_integer_pac_strip_dp_1src => cases h; exact ReadsMisc.rm_11
  case xpac_aarch64_instrs_integer_pac_strip_hint => cases h; exact ReadsExec.re_250
  case xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat =>
    cases h; exact ReadsExec.re_355
  case zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip =>
    cases h; exact ReadsExec.re_474
  case zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip =>
    cases h; exact ReadsExec.re_478
  case smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla =>
    cases h; exact ReadsMisc.rm_50
  case ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla =>
    cases h; exact ReadsMisc.rm_36
  case usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla =>
    cases h; exact ReadsMisc.rm_43
  case usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot =>
    cases h; exact ReadsExec.re_457
  case CNTD_R_S__ => cases h; exact ReadsMisc.rm_23
  case fadd_float_aarch64_instrs_float_arithmetic_add_sub => cases h; exact ReadsExec.re_170
  case fdiv_float_aarch64_instrs_float_arithmetic_div => cases h; exact ReadsExec.re_166
  case fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub => cases h; exact ReadsExec.re_168
  case fmax_float_aarch64_instrs_float_arithmetic_max_min => cases h; exact ReadsScalarFP.rs_99
  case fmaxnm_float_aarch64_instrs_float_arithmetic_max_min => cases h; exact ReadsScalarFP.rs_66
  case fmin_float_aarch64_instrs_float_arithmetic_max_min => cases h; exact ReadsScalarFP.rs_5
  case fminnm_float_aarch64_instrs_float_arithmetic_max_min => cases h; exact ReadsScalarFP.rs_35
  case fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub => cases h; exact ReadsScalarFP.rs_40
  case fmul_float_aarch64_instrs_float_arithmetic_mul_product => cases h; exact ReadsExec.re_167
  case fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub =>
    cases h; exact ReadsScalarFP.rs_51
  case fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub =>
    cases h; exact ReadsScalarFP.rs_23
  case fnmul_float_aarch64_instrs_float_arithmetic_mul_product =>
    cases h; exact ReadsScalarFP.rs_122
  case fsub_float_aarch64_instrs_float_arithmetic_add_sub => cases h; exact ReadsExec.re_169
  all_goals cases h

end IsaWitness.Forms.Export
