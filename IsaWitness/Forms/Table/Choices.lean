module
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Forms.Choices.ScalarFP0
public import IsaWitness.Forms.Choices.ScalarFP1
public import IsaWitness.Forms.Choices.VectorArith0
public import IsaWitness.Forms.Choices.VectorArith1
public import IsaWitness.Forms.Choices.VectorArith2
public import IsaWitness.Forms.Choices.SimdMem
public import IsaWitness.Forms.Choices.LoadStore0
public import IsaWitness.Forms.Choices.LoadStore1
public import IsaWitness.Forms.Choices.LoadStore2
public import IsaWitness.Forms.Choices.IntMisc0
public import IsaWitness.Forms.Choices.IntMisc1
public import IsaWitness.Forms.Choices.IntMisc2

/-!
# IsaWitness.Forms.Table.Choices: `choices_ok` dispatch over `Export.data` (D924 / D906)
-/

public section
set_option autoImplicit false
namespace IsaWitness.Forms.Export
open IsaWitness.Std IsaWitness.Std.Form

theorem choices_ok : ∀ (f : Form) (d : FormData f), IsaWitness.Forms.Export.data f = some d →
    d.AllProgs (·.ChoiceSites d.choices)

  | abs_aarch64_instrs_integer_arithmetic_unary_abs => fun _ h => by
    cases h; exact Impl.Forms.Cssc.Abs.choices_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.AbsScalar.choices_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.AbsVector.choices_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.NegScalar.choices_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.NegVector.choices_ok
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry => fun _ h => by
    cases h; exact Impl.Forms.AddSubCarry.Adc.choices_ok
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry => fun _ h => by
    cases h; exact Impl.Forms.AddSubCarry.Adcs.choices_ok
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry => fun _ h => by
    cases h; exact Impl.Forms.AddSubCarry.Sbc.choices_ok
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry => fun _ h => by
    cases h; exact Impl.Forms.AddSubCarry.Sbcs.choices_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.AddScalar.choices_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.AddVector.choices_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SubScalar.choices_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SubVector.choices_ok
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.AddSubShift.Add.choices_ok
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.AddSubShift.Adds.choices_ok
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.AddSubShift.Sub.choices_ok
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.AddSubShift.Subs.choices_ok
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate => fun _ h => by
    cases h; exact Impl.Forms.AddSubImm.Add.choices_ok
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate => fun _ h => by
    cases h; exact Impl.Forms.AddSubImm.Adds.choices_ok
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate => fun _ h => by
    cases h; exact Impl.Forms.AddSubImm.Sub.choices_ok
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate => fun _ h => by
    cases h; exact Impl.Forms.AddSubImm.Subs.choices_ok
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg => fun _ h => by
    cases h; exact Impl.Forms.AddSubExtend.Add.choices_ok
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg => fun _ h => by
    cases h; exact Impl.Forms.AddSubExtend.Adds.choices_ok
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg => fun _ h => by
    cases h; exact Impl.Forms.AddSubExtend.Sub.choices_ok
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg => fun _ h => by
    cases h; exact Impl.Forms.AddSubExtend.Subs.choices_ok
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Addhn.choices_ok
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Raddhn.choices_ok
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rsubhn.choices_ok
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Subhn.choices_ok
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.AddpVector.choices_ok
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.AddpScalar.choices_ok
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Addv.choices_ok
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel => fun _ h => by
    cases h; exact Impl.Forms.AddressRelative.Adr.choices_ok
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel => fun _ h => by
    cases h; exact Impl.Forms.AddressRelative.Adrp.choices_ok
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round => fun _ h => by
    cases h; exact Impl.Forms.Crypto.AESD.choices_ok
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round => fun _ h => by
    cases h; exact Impl.Forms.Crypto.AESE.choices_ok
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix => fun _ h => by
    cases h; exact Impl.Forms.Crypto.AESIMC.choices_ok
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix => fun _ h => by
    cases h; exact Impl.Forms.Crypto.AESMC.choices_ok
  | and_log_imm_aarch64_instrs_integer_logical_immediate => fun _ h => by
    cases h; exact Impl.Forms.LogicalImm.And.choices_ok
  | ands_log_imm_aarch64_instrs_integer_logical_immediate => fun _ h => by
    cases h; exact Impl.Forms.LogicalImm.Ands.choices_ok
  | eor_log_imm_aarch64_instrs_integer_logical_immediate => fun _ h => by
    cases h; exact Impl.Forms.LogicalImm.Eor.choices_ok
  | orr_log_imm_aarch64_instrs_integer_logical_immediate => fun _ h => by
    cases h; exact Impl.Forms.LogicalImm.Orr.choices_ok
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.And.choices_ok
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.BicReg.choices_ok
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Orn.choices_ok
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.OrrReg.choices_ok
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.LogicalShift.And.choices_ok
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.LogicalShift.Ands.choices_ok
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.LogicalShift.Bic.choices_ok
  | bics_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.LogicalShift.Bics.choices_ok
  | eon_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.LogicalShift.Eon.choices_ok
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.LogicalShift.Eor.choices_ok
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.LogicalShift.Orn.choices_ok
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact Impl.Forms.LogicalShift.Orr.choices_ok
  | asrv_aarch64_instrs_integer_shift_variable => fun _ h => by
    cases h; exact Impl.Forms.VariableShift.Asrv.choices_ok
  | lslv_aarch64_instrs_integer_shift_variable => fun _ h => by
    cases h; exact Impl.Forms.VariableShift.Lslv.choices_ok
  | lsrv_aarch64_instrs_integer_shift_variable => fun _ h => by
    cases h; exact Impl.Forms.VariableShift.Lsrv.choices_ok
  | rorv_aarch64_instrs_integer_shift_variable => fun _ h => by
    cases h; exact Impl.Forms.VariableShift.Rorv.choices_ok
  | autda_aarch64_instrs_integer_pac_autda_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Autda.choices_ok
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Autdb.choices_ok
  | autia_aarch64_instrs_integer_pac_autia_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Autia.choices_ok
  | autia_aarch64_instrs_integer_pac_autia_hint => fun _ h => by
    cases h; exact Impl.Forms.System.Autia.choices_ok
  | autib_aarch64_instrs_integer_pac_autib_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Autib.choices_ok
  | autib_aarch64_instrs_integer_pac_autib_hint => fun _ h => by
    cases h; exact Impl.Forms.System.Autib.choices_ok
  | axflag_aarch64_instrs_integer_flags_axflag => fun _ h => by
    cases h; exact Impl.Forms.FlagManipulate.Axflag.choices_ok
  | b_uncond_aarch64_instrs_branch_unconditional_immediate => fun _ h => by
    cases h; exact Impl.Forms.Branch.B.choices_ok
  | bl_aarch64_instrs_branch_unconditional_immediate => fun _ h => by
    cases h; exact Impl.Forms.Branch.BL.choices_ok
  | b_cond_aarch64_instrs_branch_conditional_cond => fun _ h => by
    cases h; exact Impl.Forms.Branch.BCond.choices_ok
  | bc_cond_aarch64_instrs_branch_conditional_hinted => fun _ h => by
    cases h; exact Impl.Forms.Branch.BCCond.choices_ok
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax => fun _ h => by
    cases h; exact Impl.Forms.Crypto.BCAX.choices_ok
  | bfm_aarch64_instrs_integer_bitfield => fun _ h => by
    cases h; exact Impl.Forms.Bitfield.Bfm.choices_ok
  | sbfm_aarch64_instrs_integer_bitfield => fun _ h => by
    cases h; exact Impl.Forms.Bitfield.Sbfm.choices_ok
  | ubfm_aarch64_instrs_integer_bitfield => fun _ h => by
    cases h; exact Impl.Forms.Bitfield.Ubfm.choices_ok
  | bic_advsimd_imm_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.BicImm.choices_ok
  | movi_advsimd_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Movi.choices_ok
  | mvni_advsimd_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Mvni.choices_ok
  | orr_advsimd_imm_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.OrrImm.choices_ok
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Bif.choices_ok
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Bit.choices_ok
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Bsl.choices_ok
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Eor.choices_ok
  | blr_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.BLR.choices_ok
  | blra_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.BLRA.choices_ok
  | br_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.BR.choices_ok
  | bra_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.BRA.choices_ok
  | ret_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.RET.choices_ok
  | reta_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.RETA.choices_ok
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint => fun _ h => by
    cases h; exact Impl.Forms.System.Brk.choices_ok
  | bti_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.Branch.BTI.choices_ok
  | chkfeat_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Chkfeat.choices_ok
  | clrbhb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Clrbhb.choices_ok
  | csdb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Csdb.choices_ok
  | dgh_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.System.Dgh.choices_ok
  | esb_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.System.Esb.choices_ok
  | gcsb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.Branch.GCSB.choices_ok
  | hint_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Hint.choices_ok
  | nop_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.System.Nop.choices_ok
  | psb_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.System.Psb.choices_ok
  | sev_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.System.Sev.choices_ok
  | sevl_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Sevl.choices_ok
  | tsb_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.System.Tsb.choices_ok
  | wfe_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.System.Wfe.choices_ok
  | wfi_aarch64_instrs_system_hints => fun _ h => by cases h; exact Impl.Forms.System.Wfi.choices_ok
  | yield_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Yield.choices_ok
  | cas_aarch64_instrs_memory_atomicops_cas_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.CAS.choices_ok
  | casb_aarch64_instrs_memory_atomicops_cas_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.CASB.choices_ok
  | cash_aarch64_instrs_memory_atomicops_cas_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.CASH.choices_ok
  | cbnz_aarch64_instrs_branch_conditional_compare => fun _ h => by
    cases h; exact Impl.Forms.Branch.CBNZ.choices_ok
  | cbz_aarch64_instrs_branch_conditional_compare => fun _ h => by
    cases h; exact Impl.Forms.Branch.CBZ.choices_ok
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register => fun _ h => by
    cases h; exact Impl.Forms.Conditional.CcmnReg.choices_ok
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register => fun _ h => by
    cases h; exact Impl.Forms.Conditional.CcmpReg.choices_ok
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate => fun _ h => by
    cases h; exact Impl.Forms.Conditional.CcmnImm.choices_ok
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate => fun _ h => by
    cases h; exact Impl.Forms.Conditional.CcmpImm.choices_ok
  | cfinv_aarch64_instrs_integer_flags_cfinv => fun _ h => by
    cases h; exact Impl.Forms.FlagManipulate.Cfinv.choices_ok
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cls.choices_ok
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Clz.choices_ok
  | cls_int_aarch64_instrs_integer_arithmetic_cnt => fun _ h => by
    cases h; exact Impl.Forms.LeadingCount.Cls.choices_ok
  | clz_int_aarch64_instrs_integer_arithmetic_cnt => fun _ h => by
    cases h; exact Impl.Forms.LeadingCount.Clz.choices_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmeqZeroScalar.choices_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmeqZero.choices_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgeZeroScalar.choices_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgeZero.choices_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgtZeroScalar.choices_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgtZero.choices_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmleZeroScalar.choices_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmleZero.choices_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.CmeqRegScalar.choices_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.CmeqReg.choices_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmtstScalar.choices_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cmtst.choices_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgeRegScalar.choices_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgeReg.choices_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgtRegScalar.choices_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgtReg.choices_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmhiScalar.choices_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cmhi.choices_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmhsScalar.choices_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cmhs.choices_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmltZeroScalar.choices_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmltZero.choices_ok
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt => fun _ h => by
    cases h; exact Impl.Forms.Cssc.Cnt.choices_ok
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cnt.choices_ok
  | crc32_aarch64_instrs_integer_crc => fun _ h => by cases h; exact Impl.Forms.Crc.Crc32.choices_ok
  | crc32c_aarch64_instrs_integer_crc => fun _ h => by
    cases h; exact Impl.Forms.Crc.Crc32c.choices_ok
  | csel_aarch64_instrs_integer_conditional_select => fun _ h => by
    cases h; exact Impl.Forms.Conditional.Csel.choices_ok
  | csinc_aarch64_instrs_integer_conditional_select => fun _ h => by
    cases h; exact Impl.Forms.Conditional.Csinc.choices_ok
  | csinv_aarch64_instrs_integer_conditional_select => fun _ h => by
    cases h; exact Impl.Forms.Conditional.Csinv.choices_ok
  | csneg_aarch64_instrs_integer_conditional_select => fun _ h => by
    cases h; exact Impl.Forms.Conditional.Csneg.choices_ok
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz => fun _ h => by
    cases h; exact Impl.Forms.Cssc.Ctz.choices_ok
  | dcps1_aarch64_instrs_system_exceptions_debug_exception => fun _ h => nomatch h
  | dcps2_aarch64_instrs_system_exceptions_debug_exception => fun _ h => nomatch h
  | dcps3_aarch64_instrs_system_exceptions_debug_exception => fun _ h => nomatch h
  | dmb_aarch64_instrs_system_barriers_dmb => fun _ h => by
    cases h; exact Impl.Forms.System.Dmb.choices_ok
  | drps_aarch64_instrs_branch_unconditional_dret => fun _ h => by
    cases h; exact Impl.Forms.Branch.DRPS.choices_ok
  | dsb_aarch64_instrs_system_barriers_dsb => fun _ h => by
    cases h; exact Impl.Forms.System.Dsb.choices_ok
  | dsb_aarch64_instrs_system_barriers_dsb_nxs => fun _ h => by
    cases h; exact Impl.Forms.System.DsbNxs.choices_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.DupScalar.choices_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.DupVector.choices_ok
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.DupGeneral.choices_ok
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.EOR3.choices_ok
  | eret_aarch64_instrs_branch_unconditional_eret => fun _ h => by
    cases h; exact Impl.Forms.Branch.ERET.choices_ok
  | ereta_aarch64_instrs_branch_unconditional_eret => fun _ h => by
    cases h; exact Impl.Forms.Branch.ERETA.choices_ok
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Ext.choices_ok
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate => fun _ h => by
    cases h; exact Impl.Forms.Extract.Extr.choices_ok
  | fabs_float_aarch64_instrs_float_arithmetic_unary => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fabs.choices_ok
  | fmov_float_aarch64_instrs_float_arithmetic_unary => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fmov.choices_ok
  | fneg_float_aarch64_instrs_float_arithmetic_unary => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fneg.choices_ok
  | fccmp_float_aarch64_instrs_float_compare_cond => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fccmp.choices_ok
  | fccmpe_float_aarch64_instrs_float_compare_cond => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fccmpe.choices_ok
  | fcmp_float_aarch64_instrs_float_compare_uncond => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcmp.choices_ok
  | fcmpe_float_aarch64_instrs_float_compare_uncond => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcmpe.choices_ok
  | fcsel_float_aarch64_instrs_float_move_fp_select => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcsel.choices_ok
  | fcvt_float_aarch64_instrs_float_convert_fp => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvt.choices_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtasHalfScalar.choices_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtasFullScalar.choices_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtasHalfVector.choices_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtasFullVector.choices_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtauHalfScalar.choices_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtauFullScalar.choices_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtauHalfVector.choices_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtauFullVector.choices_ok
  | fcvtas_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtas.choices_ok
  | fcvtau_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtau.choices_ok
  | fcvtms_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtms.choices_ok
  | fcvtmu_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtmu.choices_ok
  | fcvtns_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtns.choices_ok
  | fcvtnu_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtnu.choices_ok
  | fcvtps_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtps.choices_ok
  | fcvtpu_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtpu.choices_ok
  | fcvtzs_float_int_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtzs.choices_ok
  | fcvtzu_float_int_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtzu.choices_ok
  | fjcvtzs_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fjcvtzs.choices_ok
  | fmov_float_gen_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FmovGen.choices_ok
  | scvtf_float_int_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Scvtf.choices_ok
  | ucvtf_float_int_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Ucvtf.choices_ok
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtl.choices_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtmsHalfScalar.choices_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtmsFullScalar.choices_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtmsHalfVector.choices_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtmsFullVector.choices_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtmuHalfScalar.choices_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtmuFullScalar.choices_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtmuHalfVector.choices_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtmuFullVector.choices_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtnsHalfScalar.choices_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtnsFullScalar.choices_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtnsHalfVector.choices_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtnsFullVector.choices_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtnuHalfScalar.choices_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtnuFullScalar.choices_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtnuHalfVector.choices_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtnuFullVector.choices_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtpsHalfScalar.choices_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtpsFullScalar.choices_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtpsHalfVector.choices_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtpsFullVector.choices_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtpuHalfScalar.choices_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtpuFullScalar.choices_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtpuHalfVector.choices_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtpuFullVector.choices_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzsHalfScalar.choices_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzsFullScalar.choices_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzsHalfVector.choices_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzsFullVector.choices_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzuHalfScalar.choices_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzuFullScalar.choices_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzuHalfVector.choices_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzuFullVector.choices_ok
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtn.choices_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtxnScalar.choices_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtxnVector.choices_ok
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ToIntScaled.Fcvtzs.choices_ok
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ToIntScaled.Fcvtzu.choices_ok
  | scvtf_float_fix_aarch64_instrs_float_convert_fix => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FromIntScaled.Scvtf.choices_ok
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FromIntScaled.Ucvtf.choices_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.choices_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.choices_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.choices_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.choices_ok
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.FmovHalfImmediate.choices_ok
  | fmov_advsimd_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.FmovImmediate.choices_ok
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FmovImm.choices_ok
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegralN.Frint32x.choices_ok
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegralN.Frint32z.choices_ok
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegralN.Frint64x.choices_ok
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegralN.Frint64z.choices_ok
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.choices_ok
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.choices_ok
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.choices_ok
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.choices_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.choices_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintAVector.choices_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.choices_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintIVector.choices_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.choices_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintMVector.choices_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.choices_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintNVector.choices_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.choices_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintPVector.choices_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.choices_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintXVector.choices_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.choices_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintZVector.choices_ok
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintA.choices_ok
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintI.choices_ok
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintM.choices_ok
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintN.choices_ok
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintP.choices_ok
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintX.choices_ok
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintZ.choices_ok
  | hlt_aarch64_instrs_system_exceptions_debug_halt => fun _ h => by
    cases h; exact Impl.Forms.System.Hlt.choices_ok
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc => fun _ h => by
    cases h; exact Impl.Forms.System.Hvc.choices_ok
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.InsVector.choices_ok
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.InsGeneral.choices_ok
  | isb_aarch64_instrs_system_barriers_isb => fun _ h => by
    cases h; exact Impl.Forms.System.Isb.choices_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1Lane.choices_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1LanePost.choices_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1Replicate.choices_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1ReplicatePost.choices_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2Lane.choices_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2LanePost.choices_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2Replicate.choices_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2ReplicatePost.choices_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3Lane.choices_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3LanePost.choices_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3Replicate.choices_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3ReplicatePost.choices_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4Lane.choices_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4LanePost.choices_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4Replicate.choices_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4ReplicatePost.choices_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St1Lane.choices_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St1LanePost.choices_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St2Lane.choices_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St2LanePost.choices_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St3Lane.choices_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St3LanePost.choices_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St4Lane.choices_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St4LanePost.choices_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1.choices_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1MultiplePost.choices_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2.choices_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2MultiplePost.choices_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3.choices_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3MultiplePost.choices_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4.choices_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4MultiplePost.choices_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St1.choices_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St1MultiplePost.choices_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St2.choices_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St2MultiplePost.choices_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St3.choices_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St3MultiplePost.choices_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St4.choices_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St4MultiplePost.choices_ok
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ld64b.choices_ok
  | ldadd_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDADD.choices_ok
  | ldaddb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDADDB.choices_ok
  | ldaddh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDADDH.choices_ok
  | ldclr_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDCLR.choices_ok
  | ldclrb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDCLRB.choices_ok
  | ldclrh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDCLRH.choices_ok
  | ldeor_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDEOR.choices_ok
  | ldeorb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDEORB.choices_ok
  | ldeorh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDEORH.choices_ok
  | ldset_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSET.choices_ok
  | ldsetb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSETB.choices_ok
  | ldseth_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSETH.choices_ok
  | ldsmax_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMAX.choices_ok
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMAXB.choices_ok
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMAXH.choices_ok
  | ldsmin_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMIN.choices_ok
  | ldsminb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMINB.choices_ok
  | ldsminh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMINH.choices_ok
  | ldumax_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMAX.choices_ok
  | ldumaxb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMAXB.choices_ok
  | ldumaxh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMAXH.choices_ok
  | ldumin_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMIN.choices_ok
  | lduminb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMINB.choices_ok
  | lduminh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMINH.choices_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPR.choices_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPR_WB.choices_ok
  | ldaprb_aarch64_instrs_memory_ordered_rcpc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPRB.choices_ok
  | ldaprh_aarch64_instrs_memory_ordered_rcpc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPRH.choices_ok
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPUR.choices_ok
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURB.choices_ok
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURH.choices_ok
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURSB.choices_ok
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURSH.choices_ok
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURSW.choices_ok
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLUR.choices_ok
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLURB.choices_ok
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLURH.choices_ok
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
    => fun _ h => by
      cases h; exact Impl.Forms.SimdFpOrdered.Ldapur.choices_ok
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
    => fun _ h => by
      cases h; exact Impl.Forms.SimdFpOrdered.Stlur.choices_ok
  | ldar_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAR.choices_ok
  | ldarb_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDARB.choices_ok
  | ldarh_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDARH.choices_ok
  | ldlar_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDLAR.choices_ok
  | ldlarb_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDLARB.choices_ok
  | ldlarh_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDLARH.choices_ok
  | stllr_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLLR.choices_ok
  | stllrb_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLLRB.choices_ok
  | stllrh_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLLRH.choices_ok
  | stlr_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLR.choices_ok
  | stlr_aarch64_instrs_memory_ordered_writeback => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLR_WB.choices_ok
  | stlrb_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLRB.choices_ok
  | stlrh_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLRH.choices_ok
  | ldaxp_aarch64_instrs_memory_exclusive_pair => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDAXP.choices_ok
  | ldxp_aarch64_instrs_memory_exclusive_pair => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDXP.choices_ok
  | stlxp_aarch64_instrs_memory_exclusive_pair => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STLXP.choices_ok
  | stxp_aarch64_instrs_memory_exclusive_pair => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STXP.choices_ok
  | ldaxr_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDAXR.choices_ok
  | ldaxrb_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDAXRB.choices_ok
  | ldaxrh_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDAXRH.choices_ok
  | ldxr_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDXR.choices_ok
  | ldxrb_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDXRB.choices_ok
  | ldxrh_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDXRH.choices_ok
  | stlxr_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STLXR.choices_ok
  | stlxrb_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STLXRB.choices_ok
  | stlxrh_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STLXRH.choices_ok
  | stxr_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STXR.choices_ok
  | stxrb_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STXRB.choices_ok
  | stxrh_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STXRH.choices_ok
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDCLRP.choices_ok
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldnp.choices_ok
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Stnp.choices_ok
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.Ldnp.choices_ok
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.Stnp.choices_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.LdpPost.choices_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.LdpPre.choices_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.LdpOffset.choices_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.StpPost.choices_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.StpPre.choices_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.StpOffset.choices_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpPost.choices_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpPre.choices_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_offset => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpOffset.choices_ok
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpswPost.choices_ok
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpswPre.choices_ok
  | ldpsw_aarch64_instrs_memory_pair_general_offset => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpswOffset.choices_ok
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StpPost.choices_ok
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StpPre.choices_ok
  | stp_gen_aarch64_instrs_memory_pair_general_offset => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StpOffset.choices_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.LdrPost.choices_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.LdrPre.choices_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.SimdFpUnsigned.Ldr.choices_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.StrPost.choices_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.StrPre.choices_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.SimdFpUnsigned.Str.choices_ok
  | ldr_lit_gen_aarch64_instrs_memory_literal_general => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrLit.choices_ok
  | ldrsw_lit_aarch64_instrs_memory_literal_general => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswLit.choices_ok
  | prfm_lit_aarch64_instrs_memory_literal_general => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.PrfmLit.choices_ok
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp => fun _ h => by
    cases h; exact Impl.Forms.SimdFpLiteral.choices_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrImmPost.choices_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrImmPre.choices_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrImmU.choices_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrbImmPost.choices_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrbImmPre.choices_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrbImmU.choices_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrhImmPost.choices_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrhImmPre.choices_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrhImmU.choices_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrsbImmPost.choices_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrsbImmPre.choices_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrsbImmU.choices_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrshImmPost.choices_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrshImmPre.choices_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrshImmU.choices_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswImmPost.choices_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswImmPre.choices_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswImmU.choices_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrImmPost.choices_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrImmPre.choices_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrImmU.choices_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrbImmPost.choices_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrbImmPre.choices_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrbImmU.choices_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrhImmPost.choices_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrhImmPre.choices_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrhImmU.choices_ok
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrReg.choices_ok
  | ldrb_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrbReg.choices_ok
  | ldrh_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrhReg.choices_ok
  | ldrsb_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrsbReg.choices_ok
  | ldrsh_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrshReg.choices_ok
  | ldrsw_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswReg.choices_ok
  | prfm_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.PrfmReg.choices_ok
  | str_reg_gen_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrReg.choices_ok
  | strb_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrbReg.choices_ok
  | strh_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrhReg.choices_ok
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register => fun _ h => by
    cases h; exact Impl.Forms.SimdFpRegister.Ldr.choices_ok
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register => fun _ h => by
    cases h; exact Impl.Forms.SimdFpRegister.Str.choices_ok
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldra.choices_ok
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSETP.choices_ok
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtr.choices_ok
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrb.choices_ok
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrh.choices_ok
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrsb.choices_ok
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrsh.choices_ok
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrsw.choices_ok
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sttr.choices_ok
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sttrb.choices_ok
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sttrh.choices_ok
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.Ldur.choices_ok
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.Stur.choices_ok
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldur.choices_ok
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldurb.choices_ok
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldurh.choices_ok
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldursb.choices_ok
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldursh.choices_ok
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldursw.choices_ok
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Prfum.choices_ok
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Stur.choices_ok
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sturb.choices_ok
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sturh.choices_ok
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub => fun _ h => by
    cases h; exact Impl.Forms.Multiply.Madd.choices_ok
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub => fun _ h => by
    cases h; exact Impl.Forms.Multiply.Msub.choices_ok
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MlaVector.choices_ok
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MlsVector.choices_ok
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MlaElement.choices_ok
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MlsElement.choices_ok
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide => fun _ h => by
    cases h; exact Impl.Forms.MoveWide.Movk.choices_ok
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide => fun _ h => by
    cases h; exact Impl.Forms.MoveWide.Movn.choices_ok
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide => fun _ h => by
    cases h; exact Impl.Forms.MoveWide.Movz.choices_ok
  | mrs_aarch64_instrs_system_register_system => fun _ h => nomatch h
  | msr_reg_aarch64_instrs_system_register_system => fun _ h => nomatch h
  | msr_imm_aarch64_instrs_system_register_cpsr => fun _ h => nomatch h
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MulVector.choices_ok
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.PmulVector.choices_ok
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MulElement.choices_ok
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Not.choices_ok
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacda.choices_ok
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacdb.choices_ok
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacga.choices_ok
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacia.choices_ok
  | pacia_aarch64_instrs_integer_pac_pacia_hint => fun _ h => by
    cases h; exact Impl.Forms.System.PaciaHint.choices_ok
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacib.choices_ok
  | pacib_aarch64_instrs_integer_pac_pacib_hint => fun _ h => by
    cases h; exact Impl.Forms.System.PacibHint.choices_ok
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly => fun _ h => by
    cases h; exact Impl.Forms.Crypto.PMULL.choices_ok
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.PrfmImm.choices_ok
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.RAX1.choices_ok
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rbit.choices_ok
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit => fun _ h => by
    cases h; exact Impl.Forms.Reversal.Rbit.choices_ok
  | rev_aarch64_instrs_integer_arithmetic_rev => fun _ h => by
    cases h; exact Impl.Forms.Reversal.Rev.choices_ok
  | rev16_int_aarch64_instrs_integer_arithmetic_rev => fun _ h => by
    cases h; exact Impl.Forms.Reversal.Rev16.choices_ok
  | rev32_int_aarch64_instrs_integer_arithmetic_rev => fun _ h => by
    cases h; exact Impl.Forms.Reversal.Rev32.choices_ok
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rev16.choices_ok
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rev32.choices_ok
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rev64.choices_ok
  | rmif_aarch64_instrs_integer_flags_rmif => fun _ h => by
    cases h; exact Impl.Forms.FlagManipulate.Rmif.choices_ok
  | rprfm_reg_aarch64_instrs_memory_single_general_range => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Rprfm.choices_ok
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rshrn.choices_ok
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Shrn.choices_ok
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SabaVector.choices_ok
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SabdVector.choices_ok
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UabaVector.choices_ok
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UabdVector.choices_ok
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SabalVector.choices_ok
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SabdlVector.choices_ok
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UabalVector.choices_ok
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UabdlVector.choices_ok
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Sadalp.choices_ok
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Saddlp.choices_ok
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uadalp.choices_ok
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uaddlp.choices_ok
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Saddl.choices_ok
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ssubl.choices_ok
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uaddl.choices_ok
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Usubl.choices_ok
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Saddlv.choices_ok
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uaddlv.choices_ok
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Saddw.choices_ok
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ssubw.choices_ok
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uaddw.choices_ok
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Usubw.choices_ok
  | sb_aarch64_instrs_system_barriers_sb => fun _ h => by
    cases h; exact Impl.Forms.System.Sb.choices_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.choices_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.choices_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.choices_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.choices_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.choices_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.choices_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.choices_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.choices_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.choices_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.choices_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.choices_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.choices_ok
  | sdiv_aarch64_instrs_integer_arithmetic_div => fun _ h => by
    cases h; exact Impl.Forms.Divide.Sdiv.choices_ok
  | udiv_aarch64_instrs_integer_arithmetic_div => fun _ h => by
    cases h; exact Impl.Forms.Divide.Udiv.choices_ok
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SdotVector.choices_ok
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UdotVector.choices_ok
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SdotElement.choices_ok
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UdotElement.choices_ok
  | setf_aarch64_instrs_integer_flags_setf => fun _ h => by
    cases h; exact Impl.Forms.FlagManipulate.Setf.choices_ok
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1C.choices_ok
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1H.choices_ok
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1M.choices_ok
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1P.choices_ok
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1SU0.choices_ok
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1SU1.choices_ok
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA256H.choices_ok
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA256H2.choices_ok
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA256SU0.choices_ok
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA256SU1.choices_ok
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA512H.choices_ok
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA512H2.choices_ok
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA512SU0.choices_ok
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA512SU1.choices_ok
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.ShaddVector.choices_ok
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UhaddVector.choices_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.ShlScalar.choices_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.ShlVector.choices_ok
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Shll.choices_ok
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.ShsubVector.choices_ok
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UhsubVector.choices_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SliScalar.choices_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SliVector.choices_ok
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3PARTW1.choices_ok
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3PARTW2.choices_ok
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3SS1.choices_ok
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3TT1A.choices_ok
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3TT1B.choices_ok
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3TT2A.choices_ok
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3TT2B.choices_ok
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM4E.choices_ok
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM4EKEY.choices_ok
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => fun _ h => by
    cases h; exact Impl.Forms.Multiply.Smaddl.choices_ok
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => fun _ h => by
    cases h; exact Impl.Forms.MultiplySubLong.Smsubl.choices_ok
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => fun _ h => by
    cases h; exact Impl.Forms.Multiply.Umaddl.choices_ok
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => fun _ h => by
    cases h; exact Impl.Forms.MultiplySubLong.Umsubl.choices_ok
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg => fun _ h => by
    cases h; exact Impl.Forms.Cssc.Smax.choices_ok
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmaxVector.choices_ok
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SminVector.choices_ok
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmaxVector.choices_ok
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UminVector.choices_ok
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Smaxp.choices_ok
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Sminp.choices_ok
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Umaxp.choices_ok
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uminp.choices_ok
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Smaxv.choices_ok
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Sminv.choices_ok
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Umaxv.choices_ok
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uminv.choices_ok
  | smc_aarch64_instrs_system_exceptions_runtime_smc => fun _ h => by
    cases h; exact Impl.Forms.System.Smc.choices_ok
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg => fun _ h => by
    cases h; exact Impl.Forms.Cssc.Smin.choices_ok
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmlalVector.choices_ok
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmlslVector.choices_ok
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmlalVector.choices_ok
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmlslVector.choices_ok
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmlalElement.choices_ok
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmlslElement.choices_ok
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmlalElement.choices_ok
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmlslElement.choices_ok
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.Smov.choices_ok
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi => fun _ h => by
    cases h; exact Impl.Forms.Multiply.Smulh.choices_ok
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi => fun _ h => by
    cases h; exact Impl.Forms.Multiply.Umulh.choices_ok
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmullVector.choices_ok
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmullVector.choices_ok
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmullElement.choices_ok
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmullElement.choices_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqabsScalar.choices_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqabsVector.choices_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqnegScalar.choices_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqnegVector.choices_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqaddScalar.choices_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqaddVector.choices_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UqaddScalar.choices_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UqaddVector.choices_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlalIndexedScalar.choices_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlalIndexedVector.choices_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlslIndexedScalar.choices_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlslIndexedVector.choices_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlalScalar.choices_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlalVector.choices_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlslScalar.choices_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlslVector.choices_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmulhScalar.choices_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmulhVector.choices_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmulhScalar.choices_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmulhVector.choices_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmulhElementScalar.choices_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmulhElementVector.choices_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmulhElementScalar.choices_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmulhElementVector.choices_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmullScalar.choices_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmullVector.choices_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmullIndexedScalar.choices_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmullIndexedVector.choices_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlahScalar.choices_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlahVector.choices_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlshScalar.choices_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlshVector.choices_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlahElementScalar.choices_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlahElementVector.choices_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlshElementScalar.choices_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlshElementVector.choices_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshlScalar.choices_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshlVector.choices_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshlScalar.choices_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshlVector.choices_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrshlScalar.choices_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrshlVector.choices_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SshlScalar.choices_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SshlVector.choices_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqrshlScalar.choices_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqrshlVector.choices_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshlScalar.choices_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshlVector.choices_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrshlScalar.choices_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrshlVector.choices_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UshlScalar.choices_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ushl.choices_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshrnScalar.choices_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshrnVector.choices_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshrnScalar.choices_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshrnVector.choices_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqrshrnScalar.choices_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqrshrnVector.choices_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshrnScalar.choices_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshrnVector.choices_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshrunScalar.choices_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshrunVector.choices_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshrunScalar.choices_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshrunVector.choices_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshlImmediateScalar.choices_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshlImmediateVector.choices_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshluImmediateScalar.choices_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshluImmediateVector.choices_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshlImmediateScalar.choices_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshlImmediateVector.choices_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqsubScalar.choices_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqsubVector.choices_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UqsubScalar.choices_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UqsubVector.choices_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqxtnScalar.choices_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqxtnVector.choices_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqxtnScalar.choices_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqxtnVector.choices_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqxtunScalar.choices_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqxtunVector.choices_ok
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SrhaddVector.choices_ok
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UrhaddVector.choices_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SriScalar.choices_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SriVector.choices_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrshrScalar.choices_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrshrVector.choices_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrsraScalar.choices_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrsraVector.choices_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SshrScalar.choices_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SshrVector.choices_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SsraScalar.choices_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SsraVector.choices_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrshrScalar.choices_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrshrVector.choices_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrsraScalar.choices_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrsraVector.choices_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UshrScalar.choices_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UshrVector.choices_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UsraScalar.choices_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UsraVector.choices_ok
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Sshll.choices_ok
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ushll.choices_ok
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.St64b.choices_ok
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.St64bv.choices_ok
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0 => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.St64bv0.choices_ok
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress => fun _ h => by
    cases h; exact Impl.Forms.SubtractPointer.Subp.choices_ok
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags => fun _ h => by
    cases h; exact Impl.Forms.SubtractPointer.Subps.choices_ok
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SudotElement.choices_ok
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UsdotElement.choices_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SuqaddScalar.choices_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SuqaddVector.choices_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UsqaddScalar.choices_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UsqaddVector.choices_ok
  | svc_aarch64_instrs_system_exceptions_runtime_svc => fun _ h => by
    cases h; exact Impl.Forms.System.Svc.choices_ok
  | swp_aarch64_instrs_memory_atomicops_swp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.SWP.choices_ok
  | swpb_aarch64_instrs_memory_atomicops_swp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.SWPB.choices_ok
  | swph_aarch64_instrs_memory_atomicops_swp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.SWPH.choices_ok
  | swpp_aarch64_instrs_memory_atomicops_swp_128 => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.SWPP.choices_ok
  | sys_aarch64_instrs_system_sysops => fun _ h => nomatch h
  | sysl_aarch64_instrs_system_sysops => fun _ h => nomatch h
  | sysp_aarch64_instrs_system_sysops_128 => fun _ h => nomatch h
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.Tbl.choices_ok
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.Tbx.choices_ok
  | tbnz_aarch64_instrs_branch_conditional_test => fun _ h => by
    cases h; exact Impl.Forms.Branch.TBNZ.choices_ok
  | tbz_aarch64_instrs_branch_conditional_test => fun _ h => by
    cases h; exact Impl.Forms.Branch.TBZ.choices_ok
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Trn1.choices_ok
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Trn2.choices_ok
  | udf_perm_undef_aarch64_instrs_udf => fun _ h => by
    cases h; exact Impl.Forms.System.Udf.choices_ok
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg => fun _ h => by
    cases h; exact Impl.Forms.Cssc.Umax.choices_ok
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg => fun _ h => by
    cases h; exact Impl.Forms.Cssc.Umin.choices_ok
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.Umov.choices_ok
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Urecpe.choices_ok
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ursqrte.choices_ok
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Uzp1.choices_ok
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Uzp2.choices_ok
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet => fun _ h => nomatch h
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit => fun _ h => nomatch h
  | xaflag_aarch64_instrs_integer_flags_xaflag => fun _ h => by
    cases h; exact Impl.Forms.FlagManipulate.Xaflag.choices_ok
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar => fun _ h => by
    cases h; exact Impl.Forms.Crypto.XAR.choices_ok
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Xpac.choices_ok
  | xpac_aarch64_instrs_integer_pac_strip_hint => fun _ h => by
    cases h; exact Impl.Forms.System.XpacHint.choices_ok
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Xtn.choices_ok
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Zip1.choices_ok
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Zip2.choices_ok
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.Smmla.choices_ok
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.Ummla.choices_ok
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.Usmmla.choices_ok
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UsdotVector.choices_ok
  | CNTD_R_S__ => fun _ h => by cases h; exact Impl.Forms.Sve.Cntd.choices_ok
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fadd.choices_ok
  | fdiv_float_aarch64_instrs_float_arithmetic_div => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fdiv.choices_ok
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fmadd.choices_ok
  | fmax_float_aarch64_instrs_float_arithmetic_max_min => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.MinMax.Fmax.choices_ok
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.MinMax.Fmaxnm.choices_ok
  | fmin_float_aarch64_instrs_float_arithmetic_max_min => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.MinMax.Fmin.choices_ok
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.MinMax.Fminnm.choices_ok
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.NegatedArithmetic.Fmsub.choices_ok
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fmul.choices_ok
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.NegatedArithmetic.Fnmadd.choices_ok
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.NegatedArithmetic.Fnmsub.choices_ok
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.NegatedArithmetic.Fnmul.choices_ok
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary => fun _ h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fsub.choices_ok

end IsaWitness.Forms.Export
end
