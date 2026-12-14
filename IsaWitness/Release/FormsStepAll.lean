/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.Release.Export.FormsStepBranchAuth
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.FormsStepBranchSpecial
public import IsaWitness.Release.Export.FormsStepCrcRev
public import IsaWitness.Release.Export.FormsStepCrypto
public import IsaWitness.Release.Export.FormsStepCsscRbit
public import IsaWitness.Release.Export.FormsStepDataProcImm
public import IsaWitness.Release.Export.FormsStepDataProcRegA
public import IsaWitness.Release.Export.FormsStepDivideCond
public import IsaWitness.Release.Export.FormsStepIntegerPac
public import IsaWitness.Release.Export.FormsStepLeadingCountMul
public import IsaWitness.Release.Export.FormsStepLoadStoreAtomic
public import IsaWitness.Release.Export.FormsStepLoadStoreExcl
public import IsaWitness.Release.Export.FormsStepLoadStoreLS64
public import IsaWitness.Release.Export.FormsStepLoadStoreLitPref
public import IsaWitness.Release.Export.FormsStepLoadStoreOrderedA
public import IsaWitness.Release.Export.FormsStepLoadStoreOrderedB
public import IsaWitness.Release.Export.FormsStepLoadStoreOrderedWB
public import IsaWitness.Release.Export.FormsStepLoadStorePair
public import IsaWitness.Release.Export.FormsStepLoadStorePairEA
public import IsaWitness.Release.Export.FormsStepLoadStoreReg
public import IsaWitness.Release.Export.FormsStepLoadStoreSingle
public import IsaWitness.Release.Export.FormsStepLoadStoreUnpriv
public import IsaWitness.Release.Export.FormsStepScalarFpBasic
public import IsaWitness.Release.Export.FormsStepScalarFpBasicB
public import IsaWitness.Release.Export.FormsStepScalarFpFromFixed
public import IsaWitness.Release.Export.FormsStepScalarFpPrecMisc
public import IsaWitness.Release.Export.FormsStepScalarFpRoundInt
public import IsaWitness.Release.Export.FormsStepScalarFpToFixedA
public import IsaWitness.Release.Export.FormsStepScalarFpToFixedB
public import IsaWitness.Release.Export.FormsStepSimdFp
public import IsaWitness.Release.Export.FormsStepSimdStructure
public import IsaWitness.Release.Export.FormsStepSubpFlag
public import IsaWitness.Release.Export.FormsStepSveCntd
public import IsaWitness.Release.Export.FormsStepSysBarriers
public import IsaWitness.Release.Export.FormsStepSysHints
public import IsaWitness.Release.Export.FormsStepSysHltHint
public import IsaWitness.Release.Export.FormsStepSysPac
public import IsaWitness.Release.Export.FormsStepSysSimple
public import IsaWitness.Release.Export.FormsStepVariableShift
public import IsaWitness.Release.Export.FormsStepVectorArithBasicA
public import IsaWitness.Release.Export.FormsStepVectorArithBasicB
public import IsaWitness.Release.Export.FormsStepVectorArithMul
public import IsaWitness.Release.Export.FormsStepVectorArithReduceDisp
public import IsaWitness.Release.Export.FormsStepVectorArithSatAB
public import IsaWitness.Release.Export.FormsStepVectorArithSatLongIdx
public import IsaWitness.Release.Export.FormsStepVectorArithSatNarrowImm
public import IsaWitness.Release.Export.FormsStepVectorArithShift
public import IsaWitness.Release.Export.FormsStepVectorArithWave3B
public import IsaWitness.Release.Export.FormsStepVectorLogicalImm
public import IsaWitness.Release.Export.FormsStepVectorLogicalReg
public import IsaWitness.Release.Export.FormsStepVectorPermute
public import IsaWitness.Release.Export.FormsStepVectorTransfer

/-! # `Release.FormsStepAll`: complete 774/774 `FormData.Step` dispatch (D1072/D1124) -/

@[expose] public section
set_option autoImplicit false

namespace IsaWitness.Release.FormsStepAll
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Release.FormsStep

open Form in
public theorem formsStep_all : ∀ (f : Form) (d : FormData f),
    IsaWitness.Forms.Export.data f = some d → d.Step
  | .abs_aarch64_instrs_integer_arithmetic_unary_abs, _, h => by
    cases h; exact CsscRbit.step_abs_data
  | .abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h => by
    cases h; exact VectorArithWrap.step_AbsScalar
  | .abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h => by
    cases h; exact VectorArithWrap.step_AbsVector
  | .neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h => by
    cases h; exact VectorArithWrap.step_NegScalar
  | .neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h => by
    cases h; exact VectorArithWrap.step_NegVector
  | .adc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h => by
    cases h; exact DataProcRegA.step_adc_data
  | .adcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h => by
    cases h; exact DataProcRegA.step_adcs_data
  | .sbc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h => by
    cases h; exact DataProcRegA.step_sbc_data
  | .sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h => by
    cases h; exact DataProcRegA.step_sbcs_data
  | .add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd,
      _, h => by
    cases h; exact VectorArithWrap.step_AddScalar
  | .add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
      _, h => by
    cases h; exact VectorArithWrap.step_AddVector
  | .sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd,
      _, h => by
    cases h; exact VectorArithWrap.step_SubScalar
  | .sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
      _, h => by
    cases h; exact VectorArithWrap.step_SubVector
  | .add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_add_shift_data
  | .adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_adds_shift_data
  | .sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_sub_shift_data
  | .subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_subs_shift_data
  | .add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h => by
    cases h; exact DataProcImm.step_add_data
  | .adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h => by
    cases h; exact DataProcImm.step_adds_data
  | .sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h => by
    cases h; exact DataProcImm.step_sub_data
  | .subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h => by
    cases h; exact DataProcImm.step_subs_data
  | .add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h => by
    cases h; exact DataProcRegA.step_add_ext_data
  | .adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h => by
    cases h; exact DataProcRegA.step_adds_ext_data
  | .sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h => by
    cases h; exact DataProcRegA.step_sub_ext_data
  | .subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h => by
    cases h; exact DataProcRegA.step_subs_ext_data
  | .addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h => by
    cases h; exact VectorArithResize.step_Addhn
  | .raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h => by
    cases h; exact VectorArithResize.step_Raddhn
  | .rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h => by
    cases h; exact VectorArithResize.step_Rsubhn
  | .subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h => by
    cases h; exact VectorArithResize.step_Subhn
  | .addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair, _, h => by
    cases h; exact VectorArithHalving.step_AddpVector
  | .addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd, _, h => by
    cases h; exact VectorArithMisc2.step_AddpScalar
  | .addv_advsimd_aarch64_instrs_vector_reduce_add_simd, _, h => by
    cases h; exact VectorArithMisc2.step_Addv
  | .adr_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h => by
    cases h; exact DataProcImm.step_adr_data
  | .adrp_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h => by
    cases h; exact DataProcImm.step_adrp_data
  | .aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h => by
    cases h; exact CryptoA.step_aesd_form
  | .aese_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h => by
    cases h; exact CryptoA.step_aese_form
  | .aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h => by
    cases h; exact CryptoA.step_aesimc_form
  | .aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h => by
    cases h; exact CryptoA.step_aesmc_form
  | .and_log_imm_aarch64_instrs_integer_logical_immediate, _, h => by
    cases h; exact DataProcImm.step_and_imm_data
  | .ands_log_imm_aarch64_instrs_integer_logical_immediate, _, h => by
    cases h; exact DataProcImm.step_ands_imm_data
  | .eor_log_imm_aarch64_instrs_integer_logical_immediate, _, h => by
    cases h; exact DataProcImm.step_eor_imm_data
  | .orr_log_imm_aarch64_instrs_integer_logical_immediate, _, h => by
    cases h; exact DataProcImm.step_orr_imm_data
  | .and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h => by
    cases h; exact VectorLogicalReg.step_And
  | .bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h => by
    cases h; exact VectorLogicalReg.step_BicReg
  | .orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h => by
    cases h; exact VectorLogicalReg.step_Orn
  | .orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h => by
    cases h; exact VectorLogicalReg.step_OrrReg
  | .and_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_and_shift_data
  | .ands_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_ands_shift_data
  | .bic_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_bic_shift_data
  | .bics_aarch64_instrs_integer_logical_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_bics_shift_data
  | .eon_aarch64_instrs_integer_logical_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_eon_shift_data
  | .eor_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_eor_shift_data
  | .orn_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_orn_shift_data
  | .orr_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h => by
    cases h; exact DataProcRegA.step_orr_shift_data
  | .asrv_aarch64_instrs_integer_shift_variable, _, h => by
    cases h; exact VariableShift.step_asrv_data
  | .lslv_aarch64_instrs_integer_shift_variable, _, h => by
    cases h; exact VariableShift.step_lslv_data
  | .lsrv_aarch64_instrs_integer_shift_variable, _, h => by
    cases h; exact VariableShift.step_lsrv_data
  | .rorv_aarch64_instrs_integer_shift_variable, _, h => by
    cases h; exact VariableShift.step_rorv_data
  | .autda_aarch64_instrs_integer_pac_autda_dp_1src, _, h => by
    cases h; exact IntegerPac.step_autda_data
  | .autdb_aarch64_instrs_integer_pac_autdb_dp_1src, _, h => by
    cases h; exact IntegerPac.step_autdb_data
  | .autia_aarch64_instrs_integer_pac_autia_dp_1src, _, h => by
    cases h; exact IntegerPac.step_autia_data
  | .autia_aarch64_instrs_integer_pac_autia_hint, _, h => by
    cases h; exact SysPac.step_autia_hint_data
  | .autib_aarch64_instrs_integer_pac_autib_dp_1src, _, h => by
    cases h; exact IntegerPac.step_autib_data
  | .autib_aarch64_instrs_integer_pac_autib_hint, _, h => by
    cases h; exact SysPac.step_autib_hint_data
  | .axflag_aarch64_instrs_integer_flags_axflag, _, h => by
    cases h; exact SubpFlag.step_axflag_data
  | .b_uncond_aarch64_instrs_branch_unconditional_immediate, _, h => by
    cases h; exact BranchDirect.step_b_data
  | .bl_aarch64_instrs_branch_unconditional_immediate, _, h => by
    cases h; exact BranchGcs.step_bl_form
  | .b_cond_aarch64_instrs_branch_conditional_cond, _, h => by
    cases h; exact BranchDirect.step_bcond_data
  | .bc_cond_aarch64_instrs_branch_conditional_hinted, _, h => by
    cases h; exact BranchDirect.step_bccond_data
  | .bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, _, h => by
    cases h; exact CryptoA.step_bcax_form
  | .bfm_aarch64_instrs_integer_bitfield, _, h => by
    cases h; exact DataProcImm.step_bfm_data
  | .sbfm_aarch64_instrs_integer_bitfield, _, h => by
    cases h; exact DataProcImm.step_sbfm_data
  | .ubfm_aarch64_instrs_integer_bitfield, _, h => by
    cases h; exact DataProcImm.step_ubfm_data
  | .bic_advsimd_imm_aarch64_instrs_vector_logical, _, h => by
    cases h; exact VectorLogicalImm.step_BicImm
  | .movi_advsimd_aarch64_instrs_vector_logical, _, h => by
    cases h; exact VectorLogicalImm.step_Movi
  | .mvni_advsimd_aarch64_instrs_vector_logical, _, h => by
    cases h; exact VectorLogicalImm.step_Mvni
  | .orr_advsimd_imm_aarch64_instrs_vector_logical, _, h => by
    cases h; exact VectorLogicalImm.step_OrrImm
  | .bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h => by
    cases h; exact VectorLogicalReg.step_Bif
  | .bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h => by
    cases h; exact VectorLogicalReg.step_Bit
  | .bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h => by
    cases h; exact VectorLogicalReg.step_Bsl
  | .eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h => by
    cases h; exact VectorLogicalReg.step_Eor
  | .blr_aarch64_instrs_branch_unconditional_register, _, h => by
    cases h; exact BranchGcs.step_blr_form
  | .blra_aarch64_instrs_branch_unconditional_register, _, h => by
    cases h; exact BranchAuth.step_blra_form
  | .br_aarch64_instrs_branch_unconditional_register, _, h => by
    cases h; exact BranchDirect.step_br_data
  | .bra_aarch64_instrs_branch_unconditional_register, _, h => by
    cases h; exact BranchAuth.step_bra_form
  | .ret_aarch64_instrs_branch_unconditional_register, _, h => by
    cases h; exact BranchGcs.step_ret_form
  | .reta_aarch64_instrs_branch_unconditional_register, _, h => by
    cases h; exact BranchAuth.step_reta_form
  | .brk_aarch64_instrs_system_exceptions_debug_breakpoint, _, h => by
    cases h; exact SysBarriers.step_brk_data
  | .bti_aarch64_instrs_system_hints, _, h => by
    cases h; exact BranchSpecial.step_bti_data
  | .chkfeat_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_chkfeat_data
  | .clrbhb_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_clrbhb_data
  | .csdb_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_csdb_data
  | .dgh_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_dgh_data
  | .esb_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_esb_data
  | .gcsb_aarch64_instrs_system_hints, _, h => by
    cases h; exact BranchSpecial.step_gcsb_data
  | .hint_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHltHint.step_hint_form
  | .nop_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_nop_data
  | .psb_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_psb_data
  | .sev_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_sev_data
  | .sevl_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_sevl_data
  | .tsb_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_tsb_data
  | .wfe_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_wfe_data
  | .wfi_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_wfi_data
  | .yield_aarch64_instrs_system_hints, _, h => by
    cases h; exact SysHints.step_yield_data
  | .cas_aarch64_instrs_memory_atomicops_cas_single, _, h => by
    cases h; exact LoadStoreAtomic.step_CAS
  | .casb_aarch64_instrs_memory_atomicops_cas_single, _, h => by
    cases h; exact LoadStoreAtomic.step_CASB
  | .cash_aarch64_instrs_memory_atomicops_cas_single, _, h => by
    cases h; exact LoadStoreAtomic.step_CASH
  | .cbnz_aarch64_instrs_branch_conditional_compare, _, h => by
    cases h; exact BranchDirect.step_cbnz_data
  | .cbz_aarch64_instrs_branch_conditional_compare, _, h => by
    cases h; exact BranchDirect.step_cbz_data
  | .ccmn_reg_aarch64_instrs_integer_conditional_compare_register, _, h => by
    cases h; exact DivideCond.step_ccmn_reg_data
  | .ccmp_reg_aarch64_instrs_integer_conditional_compare_register, _, h => by
    cases h; exact DivideCond.step_ccmp_reg_data
  | .ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h => by
    cases h; exact DivideCond.step_ccmn_imm_data
  | .ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h => by
    cases h; exact DivideCond.step_ccmp_imm_data
  | .cfinv_aarch64_instrs_integer_flags_cfinv, _, h => by
    cases h; exact SubpFlag.step_cfinv_data
  | .cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h => by
    cases h; exact VectorArithMisc1.step_Cls
  | .clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h => by
    cases h; exact VectorArithMisc1.step_Clz
  | .cls_int_aarch64_instrs_integer_arithmetic_cnt, _, h => by
    cases h; exact LeadingCountMul.step_cls_data
  | .clz_int_aarch64_instrs_integer_arithmetic_cnt, _, h => by
    cases h; exact LeadingCountMul.step_clz_data
  | .cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h => by
    cases h; exact VectorArithCmpZero1.step_CmeqZeroScalar
  | .cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h => by
    cases h; exact VectorArithCmpZero1.step_CmeqZero
  | .cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h => by
    cases h; exact VectorArithCmpZero1.step_CmgeZeroScalar
  | .cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h => by
    cases h; exact VectorArithCmpZero1.step_CmgeZero
  | .cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h => by
    cases h; exact VectorArithCmpZero1.step_CmgtZeroScalar
  | .cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h => by
    cases h; exact VectorArithCmpZero2.step_CmgtZero
  | .cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h => by
    cases h; exact VectorArithCmpZero2.step_CmleZeroScalar
  | .cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h => by
    cases h; exact VectorArithCmpZero2.step_CmleZero
  | .cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h => by
    cases h; exact VectorArithCmpReg1.step_CmeqRegScalar
  | .cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h => by
    cases h; exact VectorArithCmpReg1.step_CmeqReg
  | .cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h => by
    cases h; exact VectorArithCmpReg1.step_CmtstScalar
  | .cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h => by
    cases h; exact VectorArithCmpReg1.step_Cmtst
  | .cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h => by
    cases h; exact VectorArithCmpReg1.step_CmgeRegScalar
  | .cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h => by
    cases h; exact VectorArithCmpReg1.step_CmgeReg
  | .cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h => by
    cases h; exact VectorArithCmpReg2.step_CmgtRegScalar
  | .cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h => by
    cases h; exact VectorArithCmpReg2.step_CmgtReg
  | .cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h => by
    cases h; exact VectorArithCmpReg2.step_CmhiScalar
  | .cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h => by
    cases h; exact VectorArithCmpReg2.step_Cmhi
  | .cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h => by
    cases h; exact VectorArithCmpReg2.step_CmhsScalar
  | .cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h => by
    cases h; exact VectorArithCmpReg2.step_Cmhs
  | .cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd, _, h => by
    cases h; exact VectorArithCmpZero2.step_CmltZeroScalar
  | .cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd, _, h => by
    cases h; exact VectorArithCmpZero2.step_CmltZero
  | .cnt_aarch64_instrs_integer_arithmetic_unary_cnt, _, h => by
    cases h; exact CsscRbit.step_cnt_data
  | .cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt, _, h => by
    cases h; exact VectorArithMisc1.step_Cnt
  | .crc32_aarch64_instrs_integer_crc, _, h => by
    cases h; exact CrcRev.step_crc32_data
  | .crc32c_aarch64_instrs_integer_crc, _, h => by
    cases h; exact CrcRev.step_crc32c_data
  | .csel_aarch64_instrs_integer_conditional_select, _, h => by
    cases h; exact DivideCond.step_csel_data
  | .csinc_aarch64_instrs_integer_conditional_select, _, h => by
    cases h; exact DivideCond.step_csinc_data
  | .csinv_aarch64_instrs_integer_conditional_select, _, h => by
    cases h; exact DivideCond.step_csinv_data
  | .csneg_aarch64_instrs_integer_conditional_select, _, h => by
    cases h; exact DivideCond.step_csneg_data
  | .ctz_aarch64_instrs_integer_arithmetic_unary_ctz, _, h => by
    cases h; exact CsscRbit.step_ctz_data
  | .dmb_aarch64_instrs_system_barriers_dmb, _, h => by
    cases h; exact SysSimple.step_dmb_data
  | .drps_aarch64_instrs_branch_unconditional_dret, _, h => by
    cases h; exact BranchSpecial.step_drps_data
  | .dsb_aarch64_instrs_system_barriers_dsb, _, h => by
    cases h; exact SysBarriers.step_dsb_data
  | .dsb_aarch64_instrs_system_barriers_dsb_nxs, _, h => by
    cases h; exact SysBarriers.step_dsb_nxs_data
  | .dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, _, h => by
    cases h; exact VectorTransferDupIns.step_DupScalar
  | .dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, _, h => by
    cases h; exact VectorTransferDupIns.step_DupVector
  | .dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, _, h => by
    cases h; exact VectorTransferDupIns.step_DupGeneral
  | .eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, _, h => by
    cases h; exact CryptoA.step_eor3_form
  | .eret_aarch64_instrs_branch_unconditional_eret, _, h => by
    cases h; exact BranchSpecial.step_eret_data
  | .ereta_aarch64_instrs_branch_unconditional_eret, _, h => by
    cases h; exact BranchSpecial.step_ereta_data
  | .ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, _, h => by
    cases h; exact VectorPermute.step_Ext
  | .extr_aarch64_instrs_integer_ins_ext_extract_immediate, _, h => by
    cases h; exact DataProcImm.step_extr_data
  | .fabs_float_aarch64_instrs_float_arithmetic_unary, _, h => by
    cases h; exact ScalarFpBasicA.step_fabs_form
  | .fmov_float_aarch64_instrs_float_arithmetic_unary, _, h => by
    cases h; exact ScalarFpBasicA.step_fmov_form
  | .fneg_float_aarch64_instrs_float_arithmetic_unary, _, h => by
    cases h; exact ScalarFpBasicA.step_fneg_form
  | .fccmp_float_aarch64_instrs_float_compare_cond, _, h => by
    cases h; exact ScalarFpBasicA.step_fccmp_form
  | .fccmpe_float_aarch64_instrs_float_compare_cond, _, h => by
    cases h; exact ScalarFpBasicA.step_fccmpe_form
  | .fcmp_float_aarch64_instrs_float_compare_uncond, _, h => by
    cases h; exact ScalarFpBasicA.step_fcmp_form
  | .fcmpe_float_aarch64_instrs_float_compare_uncond, _, h => by
    cases h; exact ScalarFpBasicA.step_fcmpe_form
  | .fcsel_float_aarch64_instrs_float_move_fp_select, _, h => by
    cases h; exact ScalarFpBasicA.step_fcsel_form
  | .fcvt_float_aarch64_instrs_float_convert_fp, _, h => by
    cases h; exact ScalarFpPrecMisc.step_Fcvt
  | .fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h => by
    cases h; exact SimdFpToFixedA.step_FcvtasHalfScalar
  | .fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h => by
    cases h; exact SimdFpToFixedA.step_FcvtasFullScalar
  | .fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h => by
    cases h; exact SimdFpToFixedA.step_FcvtasHalfVector
  | .fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h => by
    cases h; exact SimdFpToFixedA.step_FcvtasFullVector
  | .fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h => by
    cases h; exact SimdFpToFixedA.step_FcvtauHalfScalar
  | .fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h => by
    cases h; exact SimdFpToFixedA.step_FcvtauFullScalar
  | .fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h => by
    cases h; exact SimdFpToFixedA.step_FcvtauHalfVector
  | .fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h => by
    cases h; exact SimdFpToFixedA.step_FcvtauFullVector
  | .fcvtas_float_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed1.step_Fcvtas
  | .fcvtau_float_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed1.step_Fcvtau
  | .fcvtms_float_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed1.step_Fcvtms
  | .fcvtmu_float_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed1.step_Fcvtmu
  | .fcvtns_float_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed1.step_Fcvtns
  | .fcvtnu_float_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed1.step_Fcvtnu
  | .fcvtps_float_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed2.step_Fcvtps
  | .fcvtpu_float_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed2.step_Fcvtpu
  | .fcvtzs_float_int_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed2.step_Fcvtzs
  | .fcvtzu_float_int_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpToFixed2.step_Fcvtzu
  | .fjcvtzs_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpPrecMisc.step_Fjcvtzs
  | .fmov_float_gen_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpPrecMisc.step_FmovGen
  | .scvtf_float_int_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpFromInt.step_Scvtf
  | .ucvtf_float_int_aarch64_instrs_float_convert_int, _, h => by
    cases h; exact ScalarFpFromInt.step_Ucvtf
  | .fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen, _, h => by
    cases h; exact ScalarFpPrecMisc.step_Fcvtl
  | .fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedM.step_FcvtmsHalfScalar
  | .fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedM.step_FcvtmsFullScalar
  | .fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedM.step_FcvtmsHalfVector
  | .fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedM.step_FcvtmsFullVector
  | .fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedM.step_FcvtmuHalfScalar
  | .fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedM.step_FcvtmuFullScalar
  | .fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedM.step_FcvtmuHalfVector
  | .fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedM.step_FcvtmuFullVector
  | .fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedN.step_FcvtnsHalfScalar
  | .fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedN.step_FcvtnsFullScalar
  | .fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedN.step_FcvtnsHalfVector
  | .fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedN.step_FcvtnsFullVector
  | .fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedN.step_FcvtnuHalfScalar
  | .fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedN.step_FcvtnuFullScalar
  | .fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedN.step_FcvtnuHalfVector
  | .fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedN.step_FcvtnuFullVector
  | .fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedP.step_FcvtpsHalfScalar
  | .fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedP.step_FcvtpsFullScalar
  | .fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedP.step_FcvtpsHalfVector
  | .fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedP.step_FcvtpsFullVector
  | .fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedP.step_FcvtpuHalfScalar
  | .fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedP.step_FcvtpuFullScalar
  | .fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedP.step_FcvtpuHalfVector
  | .fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedP.step_FcvtpuFullVector
  | .fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedZ.step_FcvtzsHalfScalar
  | .fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
      _, h => by
    cases h; exact SimdFpToFixedZ.step_FcvtzsFullScalar
  | .fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedZ.step_FcvtzsHalfVector
  | .fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd,
      _, h => by
    cases h; exact SimdFpToFixedZ.step_FcvtzsFullVector
  | .fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h => by
    cases h; exact SimdFpToFixedZ.step_FcvtzuHalfScalar
  | .fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd,
      _, h => by
    cases h; exact SimdFpToFixedZ.step_FcvtzuFullScalar
  | .fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h => by
    cases h; exact SimdFpToFixedZ.step_FcvtzuHalfVector
  | .fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd,
      _, h => by
    cases h; exact SimdFpToFixedZ.step_FcvtzuFullVector
  | .fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow, _, h => by
    cases h; exact ScalarFpPrecMisc.step_Fcvtn
  | .fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd, _, h => by
    cases h; exact ScalarFpPrecMisc.step_FcvtxnScalar
  | .fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd, _, h => by
    cases h; exact ScalarFpPrecMisc.step_FcvtxnVector
  | .fcvtzs_float_fix_aarch64_instrs_float_convert_fix, _, h => by
    cases h; exact ScalarFpToFixed2.step_ToIntScaled_Fcvtzs
  | .fcvtzu_float_fix_aarch64_instrs_float_convert_fix, _, h => by
    cases h; exact ScalarFpToFixed2.step_ToIntScaled_Fcvtzu
  | .scvtf_float_fix_aarch64_instrs_float_convert_fix, _, h => by
    cases h; exact ScalarFpFromInt.step_FromIntScaled_Scvtf
  | .ucvtf_float_fix_aarch64_instrs_float_convert_fix, _, h => by
    cases h; exact ScalarFpFromInt.step_FromIntScaled_Ucvtf
  | .fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h => by
    cases h
    exact SimdFpToFixedScaled.step_SimdScaledToFixed_FcvtzsScalar
  | .fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h => by
    cases h
    exact SimdFpToFixedScaled.step_SimdScaledToFixed_FcvtzsVector
  | .fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h => by
    cases h
    exact SimdFpToFixedScaled.step_SimdScaledToFixed_FcvtzuScalar
  | .fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h => by
    cases h
    exact SimdFpToFixedScaled.step_SimdScaledToFixed_FcvtzuVector
  | .fmov_advsimd_aarch64_instrs_vector_fp16_movi, _, h => by
    cases h; exact VectorLogicalImm.step_FmovHalfImmediate
  | .fmov_advsimd_aarch64_instrs_vector_logical, _, h => by
    cases h; exact VectorLogicalImm.step_FmovImmediate
  | .fmov_float_imm_aarch64_instrs_float_move_fp_imm, _, h => by
    cases h; exact ScalarFpBasicA.step_fmovImm_form
  | .frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h => by
    cases h; exact ScalarFpRoundInt3.step_SimdN_Frint32x
  | .frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h => by
    cases h; exact ScalarFpRoundInt3.step_SimdN_Frint32z
  | .frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h => by
    cases h; exact ScalarFpRoundInt3.step_SimdN_Frint64x
  | .frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h => by
    cases h; exact ScalarFpRoundInt3.step_SimdN_Frint64z
  | .frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h => by
    cases h; exact ScalarFpRoundInt1.step_ScalarN_Frint32x
  | .frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h => by
    cases h; exact ScalarFpRoundInt1.step_ScalarN_Frint32z
  | .frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h => by
    cases h; exact ScalarFpRoundInt1.step_ScalarN_Frint64x
  | .frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h => by
    cases h; exact ScalarFpRoundInt1.step_ScalarN_Frint64z
  | .frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h => by
    cases h; exact ScalarFpRoundInt2.step_Simd_FrintAHalf
  | .frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h => by
    cases h; exact ScalarFpRoundInt3.step_Simd_FrintAVector
  | .frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h => by
    cases h; exact ScalarFpRoundInt2.step_Simd_FrintIHalf
  | .frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h => by
    cases h; exact ScalarFpRoundInt3.step_Simd_FrintIVector
  | .frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h => by
    cases h; exact ScalarFpRoundInt2.step_Simd_FrintMHalf
  | .frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h => by
    cases h; exact ScalarFpRoundInt3.step_Simd_FrintMVector
  | .frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h => by
    cases h; exact ScalarFpRoundInt2.step_Simd_FrintNHalf
  | .frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h => by
    cases h; exact ScalarFpRoundInt3.step_Simd_FrintNVector
  | .frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h => by
    cases h; exact ScalarFpRoundInt2.step_Simd_FrintPHalf
  | .frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h => by
    cases h; exact ScalarFpRoundInt3.step_Simd_FrintPVector
  | .frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h => by
    cases h; exact ScalarFpRoundInt2.step_Simd_FrintXHalf
  | .frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h => by
    cases h; exact ScalarFpRoundInt3.step_Simd_FrintXVector
  | .frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h => by
    cases h; exact ScalarFpRoundInt2.step_Simd_FrintZHalf
  | .frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h => by
    cases h; exact ScalarFpRoundInt3.step_Simd_FrintZVector
  | .frinta_float_aarch64_instrs_float_arithmetic_round_frint, _, h => by
    cases h; exact ScalarFpRoundInt1.step_Scalar_FrintA
  | .frinti_float_aarch64_instrs_float_arithmetic_round_frint, _, h => by
    cases h; exact ScalarFpRoundInt1.step_Scalar_FrintI
  | .frintm_float_aarch64_instrs_float_arithmetic_round_frint, _, h => by
    cases h; exact ScalarFpRoundInt1.step_Scalar_FrintM
  | .frintn_float_aarch64_instrs_float_arithmetic_round_frint, _, h => by
    cases h; exact ScalarFpRoundInt1.step_Scalar_FrintN
  | .frintp_float_aarch64_instrs_float_arithmetic_round_frint, _, h => by
    cases h; exact ScalarFpRoundInt1.step_Scalar_FrintP
  | .frintx_float_aarch64_instrs_float_arithmetic_round_frint, _, h => by
    cases h; exact ScalarFpRoundInt1.step_Scalar_FrintX
  | .frintz_float_aarch64_instrs_float_arithmetic_round_frint, _, h => by
    cases h; exact ScalarFpRoundInt1.step_Scalar_FrintZ
  | .hlt_aarch64_instrs_system_exceptions_debug_halt, _, h => by
    cases h; exact SysHltHint.step_hlt_form
  | .hvc_aarch64_instrs_system_exceptions_runtime_hvc, _, h => by
    cases h; exact SysSimple.step_hvc_data
  | .ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, _, h => by
    cases h; exact VectorTransferDupIns.step_InsVector
  | .ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, _, h => by
    cases h; exact VectorTransferDupIns.step_InsGeneral
  | .isb_aarch64_instrs_system_barriers_isb, _, h => by
    cases h; exact SysBarriers.step_isb_data
  | .ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_Ld1Lane
  | .ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_Ld1LanePost
  | .ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_Ld1Replicate
  | .ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_Ld1ReplicatePost
  | .ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_Ld2Lane
  | .ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_Ld2LanePost
  | .ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_Ld2Replicate
  | .ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_Ld2ReplicatePost
  | .ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_Ld3Lane
  | .ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_Ld3LanePost
  | .ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_Ld3Replicate
  | .ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_Ld3ReplicatePost
  | .ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_Ld4Lane
  | .ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_Ld4LanePost
  | .ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_Ld4Replicate
  | .ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_Ld4ReplicatePost
  | .st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_St1Lane
  | .st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_St1LanePost
  | .st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_St2Lane
  | .st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_St2LanePost
  | .st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_St3Lane
  | .st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_St3LanePost
  | .st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h => by
    cases h; exact SimdStructureSingle.step_St4Lane
  | .st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h => by
    cases h; exact SimdStructureSingle.step_St4LanePost
  | .ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h => by
    cases h; exact SimdStructureMult.step_Ld1
  | .ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h => by
    cases h; exact SimdStructureMult.step_Ld1MultiplePost
  | .ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h => by
    cases h; exact SimdStructureMult.step_Ld2
  | .ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h => by
    cases h; exact SimdStructureMult.step_Ld2MultiplePost
  | .ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h => by
    cases h; exact SimdStructureMult.step_Ld3
  | .ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h => by
    cases h; exact SimdStructureMult.step_Ld3MultiplePost
  | .ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h => by
    cases h; exact SimdStructureMult.step_Ld4
  | .ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h => by
    cases h; exact SimdStructureMult.step_Ld4MultiplePost
  | .st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h => by
    cases h; exact SimdStructureMult.step_St1
  | .st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h => by
    cases h; exact SimdStructureMult.step_St1MultiplePost
  | .st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h => by
    cases h; exact SimdStructureMult.step_St2
  | .st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h => by
    cases h; exact SimdStructureMult.step_St2MultiplePost
  | .st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h => by
    cases h; exact SimdStructureMult.step_St3
  | .st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h => by
    cases h; exact SimdStructureMult.step_St3MultiplePost
  | .st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h => by
    cases h; exact SimdStructureMult.step_St4
  | .st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h => by
    cases h; exact SimdStructureMult.step_St4MultiplePost
  | .ld64b_aarch64_instrs_memory_atomicops_ld_acc, _, h => by
    cases h; exact LoadStoreLS64.step_Ld64b
  | .ldadd_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDADD
  | .ldaddb_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDADDB
  | .ldaddh_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDADDH
  | .ldclr_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDCLR
  | .ldclrb_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDCLRB
  | .ldclrh_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDCLRH
  | .ldeor_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDEOR
  | .ldeorb_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDEORB
  | .ldeorh_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDEORH
  | .ldset_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSET
  | .ldsetb_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSETB
  | .ldseth_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSETH
  | .ldsmax_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSMAX
  | .ldsmaxb_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSMAXB
  | .ldsmaxh_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSMAXH
  | .ldsmin_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSMIN
  | .ldsminb_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSMINB
  | .ldsminh_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDSMINH
  | .ldumax_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDUMAX
  | .ldumaxb_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDUMAXB
  | .ldumaxh_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDUMAXH
  | .ldumin_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDUMIN
  | .lduminb_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDUMINB
  | .lduminh_aarch64_instrs_memory_atomicops_ld, _, h => by
    cases h; exact LoadStoreAtomic.step_LDUMINH
  | .ldapr_aarch64_instrs_memory_ordered_rcpc, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDAPR
  | .ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, _, h => by
    cases h; exact LoadStoreOrderedWB.step_LDAPR_WB
  | .ldaprb_aarch64_instrs_memory_ordered_rcpc, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDAPRB
  | .ldaprh_aarch64_instrs_memory_ordered_rcpc, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDAPRH
  | .ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_LDAPUR
  | .ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_LDAPURB
  | .ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_LDAPURH
  | .ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_LDAPURSB
  | .ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_LDAPURSH
  | .ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_LDAPURSW
  | .stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_STLUR
  | .stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_STLURB
  | .stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h => by
    cases h; exact LoadStoreOrderedB.step_STLURH
  | .ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h => by
    cases h; exact SimdFpSingle.step_simdfp_ldapur
  | .stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h => by
    cases h; exact SimdFpSingle.step_simdfp_stlur
  | .ldar_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDAR
  | .ldarb_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDARB
  | .ldarh_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDARH
  | .ldlar_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDLAR
  | .ldlarb_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDLARB
  | .ldlarh_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_LDLARH
  | .stllr_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_STLLR
  | .stllrb_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_STLLRB
  | .stllrh_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_STLLRH
  | .stlr_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_STLR
  | .stlr_aarch64_instrs_memory_ordered_writeback, _, h => by
    cases h; exact LoadStoreOrderedWB.step_STLR_WB
  | .stlrb_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_STLRB
  | .stlrh_aarch64_instrs_memory_ordered, _, h => by
    cases h; exact LoadStoreOrderedA.step_STLRH
  | .ldaxp_aarch64_instrs_memory_exclusive_pair, _, h => by
    cases h; exact LoadStorePairEA.step_LDAXP
  | .ldxp_aarch64_instrs_memory_exclusive_pair, _, h => by
    cases h; exact LoadStorePairEA.step_LDXP
  | .stlxp_aarch64_instrs_memory_exclusive_pair, _, h => by
    cases h; exact LoadStorePairEA.step_STLXP
  | .stxp_aarch64_instrs_memory_exclusive_pair, _, h => by
    cases h; exact LoadStorePairEA.step_STXP
  | .ldaxr_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_LDAXR
  | .ldaxrb_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_LDAXRB
  | .ldaxrh_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_LDAXRH
  | .ldxr_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_LDXR
  | .ldxrb_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_LDXRB
  | .ldxrh_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_LDXRH
  | .stlxr_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_STLXR
  | .stlxrb_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_STLXRB
  | .stlxrh_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_STLXRH
  | .stxr_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_STXR
  | .stxrb_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_STXRB
  | .stxrh_aarch64_instrs_memory_exclusive_single, _, h => by
    cases h; exact LoadStoreExcl.step_STXRH
  | .ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, _, h => by
    cases h; exact LoadStorePairEA.step_LDCLRP
  | .ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h => by
    cases h; exact LoadStorePair.step_Ldnp
  | .stnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h => by
    cases h; exact LoadStorePair.step_Stnp
  | .ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h => by
    cases h; exact SimdFpPairLdp.step_simdfp_ldnp
  | .stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h => by
    cases h; exact SimdFpPairStp.step_simdfp_stnp
  | .ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h => by
    cases h; exact SimdFpPairLdp.step_simdfp_ldp_post
  | .ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h => by
    cases h; exact SimdFpPairLdp.step_simdfp_ldp_pre
  | .ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h => by
    cases h; exact SimdFpPairLdp.step_simdfp_ldp_offset
  | .stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h => by
    cases h; exact SimdFpPairStp.step_simdfp_stp_post
  | .stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h => by
    cases h; exact SimdFpPairStp.step_simdfp_stp_pre
  | .stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h => by
    cases h; exact SimdFpPairStp.step_simdfp_stp_offset
  | .ldp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h => by
    cases h; exact LoadStorePair.step_LdpPost
  | .ldp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h => by
    cases h; exact LoadStorePair.step_LdpPre
  | .ldp_gen_aarch64_instrs_memory_pair_general_offset, _, h => by
    cases h; exact LoadStorePair.step_LdpOffset
  | .ldpsw_aarch64_instrs_memory_pair_general_post_idx, _, h => by
    cases h; exact LoadStorePair.step_LdpswPost
  | .ldpsw_aarch64_instrs_memory_pair_general_pre_idx, _, h => by
    cases h; exact LoadStorePair.step_LdpswPre
  | .ldpsw_aarch64_instrs_memory_pair_general_offset, _, h => by
    cases h; exact LoadStorePair.step_LdpswOffset
  | .stp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h => by
    cases h; exact LoadStorePair.step_StpPost
  | .stp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h => by
    cases h; exact LoadStorePair.step_StpPre
  | .stp_gen_aarch64_instrs_memory_pair_general_offset, _, h => by
    cases h; exact LoadStorePair.step_StpOffset
  | .ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h => by
    cases h; exact SimdFpImmediate.step_simdfp_ldr_post
  | .ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h => by
    cases h; exact SimdFpImmediate.step_simdfp_ldr_pre
  | .ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h => by
    cases h; exact SimdFpSingle.step_simdfp_ldr_unsigned
  | .str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h => by
    cases h; exact SimdFpImmediate.step_simdfp_str_post
  | .str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h => by
    cases h; exact SimdFpImmediate.step_simdfp_str_pre
  | .str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h => by
    cases h; exact SimdFpSingle.step_simdfp_str_unsigned
  | .ldr_lit_gen_aarch64_instrs_memory_literal_general, _, h => by
    cases h; exact LoadStoreLitPref.step_LdrLit
  | .ldrsw_lit_aarch64_instrs_memory_literal_general, _, h => by
    cases h; exact LoadStoreLitPref.step_LdrswLit
  | .prfm_lit_aarch64_instrs_memory_literal_general, _, h => by
    cases h; exact LoadStoreLitPref.step_PrfmLit
  | .ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, _, h => by
    cases h; exact SimdFpSingle.step_simdfp_literal
  | .ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrImmPost
  | .ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrImmPre
  | .ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_LdrImmU
  | .ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrbImmPost
  | .ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrbImmPre
  | .ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_LdrbImmU
  | .ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrhImmPost
  | .ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrhImmPre
  | .ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_LdrhImmU
  | .ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrsbImmPost
  | .ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrsbImmPre
  | .ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_LdrsbImmU
  | .ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrshImmPost
  | .ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrshImmPre
  | .ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_LdrshImmU
  | .ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrswImmPost
  | .ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_LdrswImmPre
  | .ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_LdrswImmU
  | .str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_StrImmPost
  | .str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_StrImmPre
  | .str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_StrImmU
  | .strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_StrbImmPost
  | .strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_StrbImmPre
  | .strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_StrbImmU
  | .strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h => by
    cases h; exact LoadStoreSingle.step_StrhImmPost
  | .strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h => by
    cases h; exact LoadStoreSingle.step_StrhImmPre
  | .strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreSingle.step_StrhImmU
  | .ldr_reg_gen_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_LdrReg
  | .ldrb_reg_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_LdrbReg
  | .ldrh_reg_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_LdrhReg
  | .ldrsb_reg_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_LdrsbReg
  | .ldrsh_reg_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_LdrshReg
  | .ldrsw_reg_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_LdrswReg
  | .prfm_reg_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreLitPref.step_PrfmReg
  | .str_reg_gen_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_StrReg
  | .strb_reg_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_StrbReg
  | .strh_reg_aarch64_instrs_memory_single_general_register, _, h => by
    cases h; exact LoadStoreReg.step_StrhReg
  | .ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h => by
    cases h; exact SimdFpSingle.step_simdfp_ldr_reg
  | .str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h => by
    cases h; exact SimdFpSingle.step_simdfp_str_reg
  | .ldra_aarch64_instrs_memory_single_general_immediate_signed_pac, _, h => by
    cases h; exact LoadStoreOrderedWB.step_Ldra
  | .ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, _, h => by
    cases h; exact LoadStorePairEA.step_LDSETP
  | .ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Ldtr
  | .ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Ldtrb
  | .ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Ldtrh
  | .ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Ldtrsb
  | .ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Ldtrsh
  | .ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Ldtrsw
  | .sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Sttr
  | .sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Sttrb
  | .sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h => by
    cases h; exact LoadStoreUnpriv.step_Sttrh
  | .ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h => by
    cases h; exact SimdFpImmediate.step_simdfp_ldur
  | .stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h => by
    cases h; exact SimdFpImmediate.step_simdfp_stur
  | .ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Ldur
  | .ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Ldurb
  | .ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Ldurh
  | .ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Ldursb
  | .ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Ldursh
  | .ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Ldursw
  | .prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreLitPref.step_Prfum
  | .stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Stur
  | .sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Sturb
  | .sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h => by
    cases h; exact LoadStoreSingle.step_Sturh
  | .madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h => by
    cases h; exact LeadingCountMul.step_madd_data
  | .msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h => by
    cases h; exact LeadingCountMul.step_msub_data
  | .mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h => by
    cases h; exact VectorArithMulVec.step_MlaVector
  | .mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h => by
    cases h; exact VectorArithMulVec.step_MlsVector
  | .mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h => by
    cases h; exact VectorArithMulElt.step_MlaElement
  | .mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h => by
    cases h; exact VectorArithMulElt.step_MlsElement
  | .movk_aarch64_instrs_integer_ins_ext_insert_movewide, _, h => by
    cases h; exact DataProcImm.step_movk_data
  | .movn_aarch64_instrs_integer_ins_ext_insert_movewide, _, h => by
    cases h; exact DataProcImm.step_movn_data
  | .movz_aarch64_instrs_integer_ins_ext_insert_movewide, _, h => by
    cases h; exact DataProcImm.step_movz_data
  | .mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h => by
    cases h; exact VectorArithMulVec.step_MulVector
  | .pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h => by
    cases h; exact VectorArithMulVec.step_PmulVector
  | .mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int, _, h => by
    cases h; exact VectorArithMulElt.step_MulElement
  | .not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, _, h => by
    cases h; exact VectorLogicalImm.step_Not
  | .pacda_aarch64_instrs_integer_pac_pacda_dp_1src, _, h => by
    cases h; exact IntegerPac.step_pacda_data
  | .pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src, _, h => by
    cases h; exact IntegerPac.step_pacdb_data
  | .pacga_aarch64_instrs_integer_pac_pacga_dp_2src, _, h => by
    cases h; exact IntegerPac.step_pacga_data
  | .pacia_aarch64_instrs_integer_pac_pacia_dp_1src, _, h => by
    cases h; exact IntegerPac.step_pacia_data
  | .pacia_aarch64_instrs_integer_pac_pacia_hint, _, h => by
    cases h; exact SysPac.step_pacia_hint_data
  | .pacib_aarch64_instrs_integer_pac_pacib_dp_1src, _, h => by
    cases h; exact IntegerPac.step_pacib_data
  | .pacib_aarch64_instrs_integer_pac_pacib_hint, _, h => by
    cases h; exact SysPac.step_pacib_hint_data
  | .pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly, _, h => by
    cases h; exact CryptoA.step_pmull_form
  | .prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h => by
    cases h; exact LoadStoreLitPref.step_PrfmImm
  | .rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, _, h => by
    cases h; exact CryptoA.step_rax1_form
  | .rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit, _, h => by
    cases h; exact VectorArithMisc2.step_Rbit
  | .rbit_int_aarch64_instrs_integer_arithmetic_rbit, _, h => by
    cases h; exact CsscRbit.step_rbit_data
  | .rev_aarch64_instrs_integer_arithmetic_rev, _, h => by
    cases h; exact CrcRev.step_rev_data
  | .rev16_int_aarch64_instrs_integer_arithmetic_rev, _, h => by
    cases h; exact CrcRev.step_rev16_data
  | .rev32_int_aarch64_instrs_integer_arithmetic_rev, _, h => by
    cases h; exact CrcRev.step_rev32_data
  | .rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h => by
    cases h; exact VectorArithMisc1.step_Rev16
  | .rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h => by
    cases h; exact VectorArithMisc1.step_Rev32
  | .rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h => by
    cases h; exact VectorArithMisc1.step_Rev64
  | .rmif_aarch64_instrs_integer_flags_rmif, _, h => by
    cases h; exact SubpFlag.step_rmif_data
  | .rprfm_reg_aarch64_instrs_memory_single_general_range, _, h => by
    cases h; exact LoadStoreLitPref.step_Rprfm
  | .rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h => by
    cases h; exact VectorArithShiftNarrow.step_Rshrn
  | .shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h => by
    cases h; exact VectorArithShiftNarrow.step_Shrn
  | .saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h => by
    cases h; exact VectorArithMaxDiff2.step_SabaVector
  | .sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h => by
    cases h; exact VectorArithMaxDiff2.step_SabdVector
  | .uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h => by
    cases h; exact VectorArithMaxDiff2.step_UabaVector
  | .uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h => by
    cases h; exact VectorArithMaxDiff2.step_UabdVector
  | .sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h => by
    cases h; exact VectorArithDisparate1.step_SabalVector
  | .sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h => by
    cases h; exact VectorArithDisparate1.step_SabdlVector
  | .uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h => by
    cases h; exact VectorArithDisparate1.step_UabalVector
  | .uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h => by
    cases h; exact VectorArithDisparate1.step_UabdlVector
  | .sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h => by
    cases h; exact VectorArithReduce.step_Sadalp
  | .saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h => by
    cases h; exact VectorArithReduce.step_Saddlp
  | .uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h => by
    cases h; exact VectorArithReduce.step_Uadalp
  | .uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h => by
    cases h; exact VectorArithReduce.step_Uaddlp
  | .saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h => by
    cases h; exact VectorArithDisparate1.step_Saddl
  | .ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h => by
    cases h; exact VectorArithDisparate1.step_Ssubl
  | .uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h => by
    cases h; exact VectorArithDisparate2.step_Uaddl
  | .usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h => by
    cases h; exact VectorArithDisparate2.step_Usubl
  | .saddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h => by
    cases h; exact VectorArithReduce.step_Saddlv
  | .uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h => by
    cases h; exact VectorArithReduce.step_Uaddlv
  | .saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h => by
    cases h; exact VectorArithDisparate2.step_Saddw
  | .ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h => by
    cases h; exact VectorArithDisparate2.step_Ssubw
  | .uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h => by
    cases h; exact VectorArithDisparate2.step_Uaddw
  | .usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h => by
    cases h; exact VectorArithDisparate2.step_Usubw
  | .sb_aarch64_instrs_system_barriers_sb, _, h => by
    cases h; exact SysSimple.step_sb_data
  | .scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h => by
    cases h
    exact SimdFpFromFixedScaled.step_SimdScaledFromFixed_ScvtfScalar
  | .scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h => by
    cases h
    exact SimdFpFromFixedScaled.step_SimdScaledFromFixed_ScvtfVector
  | .ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h => by
    cases h
    exact SimdFpFromFixedScaled.step_SimdScaledFromFixed_UcvtfScalar
  | .ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h => by
    cases h
    exact SimdFpFromFixedScaled.step_SimdScaledFromFixed_UcvtfVector
  | .scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h => by
    cases h
    exact SimdFpFromFixedUnscaled.step_SimdUnscaledFromFixed_ScvtfScalarHalf
  | .scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h => by
    cases h
    exact SimdFpFromFixedUnscaled.step_SimdUnscaledFromFixed_ScvtfScalarFloat
  | .scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h => by
    cases h
    exact SimdFpFromFixedUnscaled.step_SimdUnscaledFromFixed_ScvtfVectorHalf
  | .scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h => by
    cases h
    exact SimdFpFromFixedUnscaled.step_SimdUnscaledFromFixed_ScvtfVectorFloat
  | .ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h => by
    cases h
    exact SimdFpFromFixedUnscaled.step_SimdUnscaledFromFixed_UcvtfScalarHalf
  | .ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h => by
    cases h
    exact SimdFpFromFixedUnscaled.step_SimdUnscaledFromFixed_UcvtfScalarFloat
  | .ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h => by
    cases h
    exact SimdFpFromFixedUnscaled.step_SimdUnscaledFromFixed_UcvtfVectorHalf
  | .ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h => by
    cases h
    exact SimdFpFromFixedUnscaled.step_SimdUnscaledFromFixed_UcvtfVectorFloat
  | .sdiv_aarch64_instrs_integer_arithmetic_div, _, h => by
    cases h; exact DivideCond.step_sdiv_data
  | .udiv_aarch64_instrs_integer_arithmetic_div, _, h => by
    cases h; exact DivideCond.step_udiv_data
  | .sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h => by
    cases h; exact VectorArithDot1.step_SdotVector
  | .udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h => by
    cases h; exact VectorArithDot1.step_UdotVector
  | .sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h => by
    cases h; exact VectorArithDot1.step_SdotElement
  | .udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h => by
    cases h; exact VectorArithDot1.step_UdotElement
  | .setf_aarch64_instrs_integer_flags_setf, _, h => by
    cases h; exact SubpFlag.step_setf_data
  | .sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, _, h => by
    cases h; exact CryptoA.step_sha1c_form
  | .sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, _, h => by
    cases h; exact CryptoA.step_sha1h_form
  | .sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, _, h => by
    cases h; exact CryptoA.step_sha1m_form
  | .sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, _, h => by
    cases h; exact CryptoB.step_sha1p_form
  | .sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, _, h => by
    cases h; exact CryptoB.step_sha1su0_form
  | .sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, _, h => by
    cases h; exact CryptoB.step_sha1su1_form
  | .sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h => by
    cases h; exact CryptoB.step_sha256h_form
  | .sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h => by
    cases h; exact CryptoB.step_sha256h2_form
  | .sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, _, h => by
    cases h; exact CryptoB.step_sha256su0_form
  | .sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, _, h => by
    cases h; exact CryptoB.step_sha256su1_form
  | .sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, _, h => by
    cases h; exact CryptoB.step_sha512h_form
  | .sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, _, h => by
    cases h; exact CryptoB.step_sha512h2_form
  | .sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, _, h => by
    cases h; exact CryptoB.step_sha512su0_form
  | .sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, _, h => by
    cases h; exact CryptoB.step_sha512su1_form
  | .shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating,
      _, h => by
    cases h; exact VectorArithHalving.step_ShaddVector
  | .uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating,
      _, h => by
    cases h; exact VectorArithHalving.step_UhaddVector
  | .shl_advsimd_aarch64_instrs_vector_shift_left_sisd, _, h => by
    cases h; exact VectorArithShiftLeft.step_ShlScalar
  | .shl_advsimd_aarch64_instrs_vector_shift_left_simd, _, h => by
    cases h; exact VectorArithShiftLeft.step_ShlVector
  | .shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift, _, h => by
    cases h; exact VectorArithResize.step_Shll
  | .shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h => by
    cases h; exact VectorArithHalving.step_ShsubVector
  | .uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h => by
    cases h; exact VectorArithHalving.step_UhsubVector
  | .sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd, _, h => by
    cases h; exact VectorArithShiftLeft.step_SliScalar
  | .sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd, _, h => by
    cases h; exact VectorArithShiftLeft.step_SliVector
  | .sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, _, h => by
    cases h; exact CryptoC.step_sm3partw1_form
  | .sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, _, h => by
    cases h; exact CryptoC.step_sm3partw2_form
  | .sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, _, h => by
    cases h; exact CryptoC.step_sm3ss1_form
  | .sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, _, h => by
    cases h; exact CryptoC.step_sm3tt1a_form
  | .sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, _, h => by
    cases h; exact CryptoC.step_sm3tt1b_form
  | .sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, _, h => by
    cases h; exact CryptoC.step_sm3tt2a_form
  | .sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, _, h => by
    cases h; exact CryptoC.step_sm3tt2b_form
  | .sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, _, h => by
    cases h; exact CryptoC.step_sm4e_form
  | .sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, _, h => by
    cases h; exact CryptoC.step_sm4ekey_form
  | .smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h => by
    cases h; exact LeadingCountMul.step_smaddl_data
  | .smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h => by
    cases h; exact LeadingCountMul.step_smsubl_data
  | .umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h => by
    cases h; exact LeadingCountMul.step_umaddl_data
  | .umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h => by
    cases h; exact LeadingCountMul.step_umsubl_data
  | .smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg, _, h => by
    cases h; exact CsscRbit.step_smax_data
  | .smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h => by
    cases h; exact VectorArithMaxDiff1.step_SmaxVector
  | .smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h => by
    cases h; exact VectorArithMaxDiff1.step_SminVector
  | .umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h => by
    cases h; exact VectorArithMaxDiff1.step_UmaxVector
  | .umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h => by
    cases h; exact VectorArithMaxDiff1.step_UminVector
  | .smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h => by
    cases h; exact VectorArithMaxDiff1.step_Smaxp
  | .sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h => by
    cases h; exact VectorArithMaxDiff1.step_Sminp
  | .umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h => by
    cases h; exact VectorArithMaxDiff2.step_Umaxp
  | .uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h => by
    cases h; exact VectorArithMaxDiff2.step_Uminp
  | .smaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h => by
    cases h; exact VectorArithReduceMax.step_Smaxv
  | .sminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h => by
    cases h; exact VectorArithReduceMax.step_Sminv
  | .umaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h => by
    cases h; exact VectorArithReduceMax.step_Umaxv
  | .uminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h => by
    cases h; exact VectorArithReduceMax.step_Uminv
  | .smc_aarch64_instrs_system_exceptions_runtime_smc, _, h => by
    cases h; exact SysSimple.step_smc_data
  | .smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg, _, h => by
    cases h; exact CsscRbit.step_smin_data
  | .smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h => by
    cases h; exact VectorArithMulLongVec.step_SmlalVector
  | .smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h => by
    cases h; exact VectorArithMulLongVec.step_SmlslVector
  | .umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h => by
    cases h; exact VectorArithMulLongVec.step_UmlalVector
  | .umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h => by
    cases h; exact VectorArithMulLongVec.step_UmlslVector
  | .smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h => by
    cases h; exact VectorArithMulLongElt.step_SmlalElement
  | .smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h => by
    cases h; exact VectorArithMulLongElt.step_SmlslElement
  | .umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h => by
    cases h; exact VectorArithMulLongElt.step_UmlalElement
  | .umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h => by
    cases h; exact VectorArithMulLongElt.step_UmlslElement
  | .smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, _, h => by
    cases h; exact VectorTransferMoveTbl.step_Smov
  | .smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h => by
    cases h; exact LeadingCountMul.step_smulh_data
  | .umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h => by
    cases h; exact LeadingCountMul.step_umulh_data
  | .smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h => by
    cases h; exact VectorArithMulLongVec.step_SmullVector
  | .umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h => by
    cases h; exact VectorArithMulLongVec.step_UmullVector
  | .smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h => by
    cases h; exact VectorArithMulLongElt.step_SmullElement
  | .umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h => by
    cases h; exact VectorArithMulLongElt.step_UmullElement
  | .sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h => by
    cases h; exact VectorArithSatA2.step_SqabsScalar
  | .sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h => by
    cases h; exact VectorArithSatA2.step_SqabsVector
  | .sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h => by
    cases h; exact VectorArithSatA2.step_SqnegScalar
  | .sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h => by
    cases h; exact VectorArithSatA2.step_SqnegVector
  | .sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h => by
    cases h; exact VectorArithSatA1.step_SqaddScalar
  | .sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h => by
    cases h; exact VectorArithSatA1.step_SqaddVector
  | .uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h => by
    cases h; exact VectorArithSatA1.step_UqaddScalar
  | .uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h => by
    cases h; exact VectorArithSatA1.step_UqaddVector
  | .sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd,
      _, h => by
    cases h; exact VectorArithSatLong2.step_SqdmlalIndexedScalar
  | .sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd,
      _, h => by
    cases h; exact VectorArithSatLong2.step_SqdmlalIndexedVector
  | .sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd,
      _, h => by
    cases h; exact VectorArithSatLong2.step_SqdmlslIndexedScalar
  | .sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd,
      _, h => by
    cases h; exact VectorArithSatLong2.step_SqdmlslIndexedVector
  | .sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd,
      _, h => by
    cases h; exact VectorArithSatLong1.step_SqdmlalScalar
  | .sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd,
      _, h => by
    cases h; exact VectorArithSatLong1.step_SqdmlalVector
  | .sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd,
      _, h => by
    cases h; exact VectorArithSatLong1.step_SqdmlslScalar
  | .sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd,
      _, h => by
    cases h; exact VectorArithSatLong1.step_SqdmlslVector
  | .sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd,
      _, h => by
    cases h; exact VectorArithSatB3.step_SqdmulhScalar
  | .sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd,
      _, h => by
    cases h; exact VectorArithSatB3.step_SqdmulhVector
  | .sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd,
      _, h => by
    cases h; exact VectorArithSatB3.step_SqrdmulhScalar
  | .sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd,
      _, h => by
    cases h; exact VectorArithSatB3.step_SqrdmulhVector
  | .sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h => by
    cases h; exact VectorArithSatIdx.step_SqdmulhElementScalar
  | .sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h => by
    cases h; exact VectorArithSatIdx.step_SqdmulhElementVector
  | .sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h => by
    cases h; exact VectorArithSatIdx.step_SqrdmulhElementScalar
  | .sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h => by
    cases h; exact VectorArithSatIdx.step_SqrdmulhElementVector
  | .sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd,
      _, h => by
    cases h; exact VectorArithSatLong1.step_SqdmullScalar
  | .sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd,
      _, h => by
    cases h; exact VectorArithSatLong1.step_SqdmullVector
  | .sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd, _, h => by
    cases h; exact VectorArithSatLong2.step_SqdmullIndexedScalar
  | .sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd, _, h => by
    cases h; exact VectorArithSatLong2.step_SqdmullIndexedVector
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h => by
    cases h; exact VectorArithSatB3.step_SqrdmlahScalar
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h => by
    cases h; exact VectorArithSatB3.step_SqrdmlahVector
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h => by
    cases h; exact VectorArithSatB3.step_SqrdmlshScalar
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h => by
    cases h; exact VectorArithSatB3.step_SqrdmlshVector
  | .sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd,
      _, h => by
    cases h; exact VectorArithSatIdx.step_SqrdmlahElementScalar
  | .sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd,
      _, h => by
    cases h; exact VectorArithSatIdx.step_SqrdmlahElementVector
  | .sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd,
      _, h => by
    cases h; exact VectorArithSatIdx.step_SqrdmlshElementScalar
  | .sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd,
      _, h => by
    cases h; exact VectorArithSatIdx.step_SqrdmlshElementVector
  | .sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h => by
    cases h; exact VectorArithSatB1.step_SqrshlScalar
  | .sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h => by
    cases h; exact VectorArithSatB1.step_SqrshlVector
  | .sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h => by
    cases h; exact VectorArithSatB1.step_SqshlScalar
  | .sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h => by
    cases h; exact VectorArithSatB1.step_SqshlVector
  | .srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h => by
    cases h; exact VectorArithSatB2.step_SrshlScalar
  | .srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h => by
    cases h; exact VectorArithSatB2.step_SrshlVector
  | .sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h => by
    cases h; exact VectorArithSatB2.step_SshlScalar
  | .sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h => by
    cases h; exact VectorArithSatB2.step_SshlVector
  | .uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h => by
    cases h; exact VectorArithSatB1.step_UqrshlScalar
  | .uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h => by
    cases h; exact VectorArithSatB1.step_UqrshlVector
  | .uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h => by
    cases h; exact VectorArithSatB1.step_UqshlScalar
  | .uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h => by
    cases h; exact VectorArithSatB1.step_UqshlVector
  | .urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h => by
    cases h; exact VectorArithSatB2.step_UrshlScalar
  | .urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h => by
    cases h; exact VectorArithSatB2.step_UrshlVector
  | .ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h => by
    cases h; exact VectorArithSatB2.step_UshlScalar
  | .ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h => by
    cases h; exact VectorArithMisc2.step_Ushl
  | .sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h => by
    cases h; exact VectorArithSatNarrow2.step_SqrshrnScalar
  | .sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h => by
    cases h; exact VectorArithSatImmZero.step_SqrshrnVector
  | .sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h => by
    cases h; exact VectorArithSatNarrow2.step_SqshrnScalar
  | .sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h => by
    cases h; exact VectorArithSatNarrow2.step_SqshrnVector
  | .uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h => by
    cases h; exact VectorArithSatNarrow3.step_UqrshrnScalar
  | .uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h => by
    cases h; exact VectorArithSatImmZero.step_UqrshrnVector
  | .uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h => by
    cases h; exact VectorArithSatNarrow3.step_UqshrnScalar
  | .uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h => by
    cases h; exact VectorArithSatNarrow3.step_UqshrnVector
  | .sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h => by
    cases h; exact VectorArithSatNarrow3.step_SqrshrunScalar
  | .sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h => by
    cases h; exact VectorArithSatImmZero.step_SqrshrunVector
  | .sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h => by
    cases h; exact VectorArithSatNarrow2.step_SqshrunScalar
  | .sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h => by
    cases h; exact VectorArithSatNarrow2.step_SqshrunVector
  | .sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h => by
    cases h; exact VectorArithSatImm.step_SqshlImmediateScalar
  | .sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h => by
    cases h; exact VectorArithSatImm.step_SqshlImmediateVector
  | .sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd, _, h => by
    cases h; exact VectorArithSatImm.step_SqshluImmediateScalar
  | .sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd, _, h => by
    cases h; exact VectorArithSatImm.step_SqshluImmediateVector
  | .uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h => by
    cases h; exact VectorArithSatImm.step_UqshlImmediateScalar
  | .uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h => by
    cases h; exact VectorArithSatImm.step_UqshlImmediateVector
  | .sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h => by
    cases h; exact VectorArithSatA1.step_SqsubScalar
  | .sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h => by
    cases h; exact VectorArithSatA1.step_SqsubVector
  | .uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h => by
    cases h; exact VectorArithSatA1.step_UqsubScalar
  | .uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h => by
    cases h; exact VectorArithSatA1.step_UqsubVector
  | .sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h => by
    cases h; exact VectorArithSatNarrow1.step_SqxtnScalar
  | .sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h => by
    cases h; exact VectorArithSatNarrow1.step_SqxtnVector
  | .uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h => by
    cases h; exact VectorArithSatNarrow1.step_UqxtnScalar
  | .uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h => by
    cases h; exact VectorArithSatNarrow1.step_UqxtnVector
  | .sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd, _, h => by
    cases h; exact VectorArithSatNarrow1.step_SqxtunScalar
  | .sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd, _, h => by
    cases h; exact VectorArithSatNarrow1.step_SqxtunVector
  | .srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h => by
    cases h; exact VectorArithHalving.step_SrhaddVector
  | .urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h => by
    cases h; exact VectorArithHalving.step_UrhaddVector
  | .sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd, _, h => by
    cases h; exact VectorArithShiftLeft.step_SriScalar
  | .sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd, _, h => by
    cases h; exact VectorArithShiftLeft.step_SriVector
  | .srshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h => by
    cases h; exact VectorArithShiftRightScalar1.step_SrshrScalar
  | .srshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h => by
    cases h; exact VectorArithShiftRightVector2.step_SrshrVector
  | .srsra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h => by
    cases h; exact VectorArithShiftRightScalar2.step_SrsraScalar
  | .srsra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h => by
    cases h; exact VectorArithShiftRightVector4.step_SrsraVector
  | .sshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h => by
    cases h; exact VectorArithShiftRightScalar1.step_SshrScalar
  | .sshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h => by
    cases h; exact VectorArithShiftRightVector1.step_SshrVector
  | .ssra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h => by
    cases h; exact VectorArithShiftRightScalar2.step_SsraScalar
  | .ssra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h => by
    cases h; exact VectorArithShiftRightVector3.step_SsraVector
  | .urshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h => by
    cases h; exact VectorArithShiftRightScalar3.step_UrshrScalar
  | .urshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h => by
    cases h; exact VectorArithShiftRightVector6.step_UrshrVector
  | .ursra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h => by
    cases h; exact VectorArithShiftRightScalar4.step_UrsraScalar
  | .ursra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h => by
    cases h; exact VectorArithShiftRightVector8.step_UrsraVector
  | .ushr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h => by
    cases h; exact VectorArithShiftRightScalar3.step_UshrScalar
  | .ushr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h => by
    cases h; exact VectorArithShiftRightVector5.step_UshrVector
  | .usra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h => by
    cases h; exact VectorArithShiftRightScalar4.step_UsraScalar
  | .usra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h => by
    cases h; exact VectorArithShiftRightVector7.step_UsraVector
  | .sshll_advsimd_aarch64_instrs_vector_shift_left_long, _, h => by
    cases h; exact VectorArithShiftLong.step_Sshll
  | .ushll_advsimd_aarch64_instrs_vector_shift_left_long, _, h => by
    cases h; exact VectorArithShiftLong.step_Ushll
  | .st64b_aarch64_instrs_memory_atomicops_st_acc_st64b, _, h => by
    cases h; exact LoadStoreLS64.step_St64b
  | .st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv, _, h => by
    cases h; exact LoadStoreLS64.step_St64bv
  | .st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0, _, h => by
    cases h; exact LoadStoreLS64.step_St64bv0
  | .subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress, _, h => by
    cases h; exact SubpFlag.step_subp_data
  | .subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, _, h => by
    cases h; exact SubpFlag.step_subps_data
  | .sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h => by
    cases h; exact VectorArithDot2.step_SudotElement
  | .usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h => by
    cases h; exact VectorArithDot2.step_UsdotElement
  | .suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h => by
    cases h; exact VectorArithSatA2.step_SuqaddScalar
  | .suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h => by
    cases h; exact VectorArithSatA2.step_SuqaddVector
  | .usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h => by
    cases h; exact VectorArithSatA2.step_UsqaddScalar
  | .usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h => by
    cases h; exact VectorArithSatA2.step_UsqaddVector
  | .svc_aarch64_instrs_system_exceptions_runtime_svc, _, h => by
    cases h; exact SysSimple.step_svc_data
  | .swp_aarch64_instrs_memory_atomicops_swp, _, h => by
    cases h; exact LoadStoreAtomic.step_SWP
  | .swpb_aarch64_instrs_memory_atomicops_swp, _, h => by
    cases h; exact LoadStoreAtomic.step_SWPB
  | .swph_aarch64_instrs_memory_atomicops_swp, _, h => by
    cases h; exact LoadStoreAtomic.step_SWPH
  | .swpp_aarch64_instrs_memory_atomicops_swp_128, _, h => by
    cases h; exact LoadStorePairEA.step_SWPP
  | .tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h => by
    cases h; exact VectorTransferMoveTbl.step_Tbl
  | .tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h => by
    cases h; exact VectorTransferMoveTbl.step_Tbx
  | .tbnz_aarch64_instrs_branch_conditional_test, _, h => by
    cases h; exact BranchDirect.step_tbnz_data
  | .tbz_aarch64_instrs_branch_conditional_test, _, h => by
    cases h; exact BranchDirect.step_tbz_data
  | .trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h => by
    cases h; exact VectorPermute.step_Trn1
  | .trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h => by
    cases h; exact VectorPermute.step_Trn2
  | .udf_perm_undef_aarch64_instrs_udf, _, h => by
    cases h; exact SysSimple.step_udf_data
  | .umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg, _, h => by
    cases h; exact CsscRbit.step_umax_data
  | .umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg, _, h => by
    cases h; exact CsscRbit.step_umin_data
  | .umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, _, h => by
    cases h; exact VectorTransferMoveTbl.step_Umov
  | .urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, _, h => by
    cases h; exact VectorArithMatRecip.step_Urecpe
  | .ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, _, h => by
    cases h; exact VectorArithMatRecip.step_Ursqrte
  | .uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h => by
    cases h; exact VectorPermute.step_Uzp1
  | .uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h => by
    cases h; exact VectorPermute.step_Uzp2
  | .xaflag_aarch64_instrs_integer_flags_xaflag, _, h => by
    cases h; exact SubpFlag.step_xaflag_data
  | .xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, _, h => by
    cases h; exact CryptoC.step_xar_form
  | .xpac_aarch64_instrs_integer_pac_strip_dp_1src, _, h => by
    cases h; exact IntegerPac.step_xpac_data
  | .xpac_aarch64_instrs_integer_pac_strip_hint, _, h => by
    cases h; exact SysSimple.step_xpac_hint_data
  | .xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat, _, h => by
    cases h; exact VectorArithResize.step_Xtn
  | .zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h => by
    cases h; exact VectorPermute.step_Zip1
  | .zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h => by
    cases h; exact VectorPermute.step_Zip2
  | .smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h => by
    cases h; exact VectorArithMatRecip.step_Smmla
  | .ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h => by
    cases h; exact VectorArithMatRecip.step_Ummla
  | .usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h => by
    cases h; exact VectorArithMatRecip.step_Usmmla
  | .usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, _, h => by
    cases h; exact VectorArithDot2.step_UsdotVector
  | .CNTD_R_S__, _, h => by cases h; exact SveCntd.step_cntd_form
  | .fadd_float_aarch64_instrs_float_arithmetic_add_sub, _, h => by
    cases h; exact ScalarFpArith.step_fadd_form
  | .fdiv_float_aarch64_instrs_float_arithmetic_div, _, h => by
    cases h; exact ScalarFpArith.step_fdiv_form
  | .fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h => by
    cases h; exact ScalarFpArith.step_fmadd_form
  | .fmax_float_aarch64_instrs_float_arithmetic_max_min, _, h => by
    cases h; exact ScalarFpMinMaxNeg.step_fmax_form
  | .fmaxnm_float_aarch64_instrs_float_arithmetic_max_min, _, h => by
    cases h; exact ScalarFpMinMaxNeg.step_fmaxnm_form
  | .fmin_float_aarch64_instrs_float_arithmetic_max_min, _, h => by
    cases h; exact ScalarFpMinMaxNeg.step_fmin_form
  | .fminnm_float_aarch64_instrs_float_arithmetic_max_min, _, h => by
    cases h; exact ScalarFpMinMaxNeg.step_fminnm_form
  | .fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h => by
    cases h; exact ScalarFpMinMaxNeg.step_fmsub_form
  | .fmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h => by
    cases h; exact ScalarFpArith.step_fmul_form
  | .fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h => by
    cases h; exact ScalarFpMinMaxNeg.step_fnmadd_form
  | .fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h => by
    cases h; exact ScalarFpMinMaxNeg.step_fnmsub_form
  | .fnmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h => by
    cases h; exact ScalarFpMinMaxNeg.step_fnmul_form
  | .fsub_float_aarch64_instrs_float_arithmetic_add_sub, _, h => by
    cases h; exact ScalarFpArith.step_fsub_form
  | .dcps1_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | .dcps2_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | .dcps3_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | .mrs_aarch64_instrs_system_register_system, _, h => nomatch h
  | .msr_reg_aarch64_instrs_system_register_system, _, h => nomatch h
  | .msr_imm_aarch64_instrs_system_register_cpsr, _, h => nomatch h
  | .sys_aarch64_instrs_system_sysops, _, h => nomatch h
  | .sysl_aarch64_instrs_system_sysops, _, h => nomatch h
  | .sysp_aarch64_instrs_system_sysops_128, _, h => nomatch h
  | .wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, h => nomatch h
  | .wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, h => nomatch h
  | .fsqrt_float_aarch64_instrs_float_arithmetic_unary, _, h => nomatch h

end IsaWitness.Release.FormsStepAll
