module
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Forms.AddSubCarry.Writes0
public import IsaWitness.Forms.AddSubExtend.Writes0
public import IsaWitness.Forms.AddSubImm.Writes0
public import IsaWitness.Forms.AddSubShift.Writes0
public import IsaWitness.Forms.AddressRelative.Writes0
public import IsaWitness.Forms.Bitfield.Writes0
public import IsaWitness.Forms.Branch.Writes0_0
public import IsaWitness.Forms.Branch.Writes0_1
public import IsaWitness.Forms.Conditional.Writes0
public import IsaWitness.Forms.Crc.Writes0
public import IsaWitness.Forms.Crypto.Writes0_0
public import IsaWitness.Forms.Crypto.Writes0_1
public import IsaWitness.Forms.Crypto.Writes0_2
public import IsaWitness.Forms.Cssc.Writes0
public import IsaWitness.Forms.Divide.Writes0
public import IsaWitness.Forms.Extract.Writes0
public import IsaWitness.Forms.FlagManipulate.Writes0
public import IsaWitness.Forms.IntegerPac.Writes0
public import IsaWitness.Forms.LeadingCount.Writes0
public import IsaWitness.Forms.LoadStore.Writes0_0
public import IsaWitness.Forms.LoadStore.Writes0_1
public import IsaWitness.Forms.LoadStore.Writes0_2
public import IsaWitness.Forms.LoadStore.Writes0_3
public import IsaWitness.Forms.LoadStore.Writes0_4
public import IsaWitness.Forms.LoadStore.Writes0_5
public import IsaWitness.Forms.LoadStore.Writes0_6
public import IsaWitness.Forms.LoadStore.Writes0_7
public import IsaWitness.Forms.LoadStore.Writes1_0
public import IsaWitness.Forms.LoadStore.Writes1_1
public import IsaWitness.Forms.LoadStore.Writes1_2
public import IsaWitness.Forms.LoadStore.Writes1_3
public import IsaWitness.Forms.LoadStore.Writes1_4
public import IsaWitness.Forms.LogicalImm.Writes0
public import IsaWitness.Forms.LogicalShift.Writes0
public import IsaWitness.Forms.MoveWide.Writes0
public import IsaWitness.Forms.Multiply.Writes0
public import IsaWitness.Forms.MultiplySubLong.Writes0
public import IsaWitness.Forms.Reversal.Writes0
public import IsaWitness.Forms.ScalarFP.Writes0_0
public import IsaWitness.Forms.ScalarFP.Writes0_1
public import IsaWitness.Forms.ScalarFP.Writes0_2
public import IsaWitness.Forms.ScalarFP.Writes0_3
public import IsaWitness.Forms.ScalarFP.Writes0_4
public import IsaWitness.Forms.ScalarFP.Writes0_5
public import IsaWitness.Forms.ScalarFP.Writes0_6
public import IsaWitness.Forms.ScalarFP.Writes0_7
public import IsaWitness.Forms.ScalarFP.Writes1_0
public import IsaWitness.Forms.ScalarFP.Writes1_1
public import IsaWitness.Forms.ScalarFP.Writes1_2
public import IsaWitness.Forms.ScalarFP.Writes1_3
public import IsaWitness.Forms.SimdFpImmediate.Writes0
public import IsaWitness.Forms.SimdFpLiteral.Writes0
public import IsaWitness.Forms.SimdFpOrdered.Writes0
public import IsaWitness.Forms.SimdFpPair.Writes0
public import IsaWitness.Forms.SimdFpRegister.Writes0
public import IsaWitness.Forms.SimdFpUnsigned.Writes0
public import IsaWitness.Forms.SimdStructure.Writes0_0
public import IsaWitness.Forms.SimdStructure.Writes0_1
public import IsaWitness.Forms.SimdStructure.Writes0_2
public import IsaWitness.Forms.SimdStructure.Writes0_3
public import IsaWitness.Forms.SubtractPointer.Writes0
public import IsaWitness.Forms.Sve.Writes0
public import IsaWitness.Forms.System.Writes0_0
public import IsaWitness.Forms.System.Writes0_1
public import IsaWitness.Forms.System.Writes0_2
public import IsaWitness.Forms.VariableShift.Writes0
public import IsaWitness.Forms.VectorArithmetic.Writes0_0
public import IsaWitness.Forms.VectorArithmetic.Writes0_1
public import IsaWitness.Forms.VectorArithmetic.Writes0_2
public import IsaWitness.Forms.VectorArithmetic.Writes0_3
public import IsaWitness.Forms.VectorArithmetic.Writes0_4
public import IsaWitness.Forms.VectorArithmetic.Writes0_5
public import IsaWitness.Forms.VectorArithmetic.Writes0_6
public import IsaWitness.Forms.VectorArithmetic.Writes0_7
public import IsaWitness.Forms.VectorArithmetic.Writes1_0
public import IsaWitness.Forms.VectorArithmetic.Writes1_1
public import IsaWitness.Forms.VectorArithmetic.Writes1_2
public import IsaWitness.Forms.VectorArithmetic.Writes1_3
public import IsaWitness.Forms.VectorArithmetic.Writes1_4
public import IsaWitness.Forms.VectorArithmetic.Writes1_5
public import IsaWitness.Forms.VectorArithmetic.Writes1_6
public import IsaWitness.Forms.VectorArithmetic.Writes1_7
public import IsaWitness.Forms.VectorArithmetic.Writes2_0
public import IsaWitness.Forms.VectorArithmetic.Writes2_1
public import IsaWitness.Forms.VectorArithmetic.Writes2_2
public import IsaWitness.Forms.VectorArithmetic.Writes2_3
public import IsaWitness.Forms.VectorLogical.Writes0_0
public import IsaWitness.Forms.VectorLogical.Writes0_1
public import IsaWitness.Forms.VectorPermute.Writes0
public import IsaWitness.Forms.VectorTransfer.Writes0

/-! Dispatch of the per-form write-footprint facts over `Export.data` (gen_export.py, D852). -/

public section
set_option autoImplicit false
namespace IsaWitness.Forms
open IsaWitness.Std IsaWitness.Forms.Impl

open Form in
theorem Export.writes_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.AllProgs (·.Writes d.writes)
  | abs_aarch64_instrs_integer_arithmetic_unary_abs, _, h
    => by cases h; exact Forms.Cssc.Abs.writes_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsScalar.writes_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsVector.writes_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegScalar.writes_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegVector.writes_ok
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adc.writes_ok
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adcs.writes_ok
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbc.writes_ok
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbcs.writes_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddScalar.writes_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddVector.writes_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubScalar.writes_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubVector.writes_ok
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Add.writes_ok
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Adds.writes_ok
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Sub.writes_ok
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Subs.writes_ok
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Add.writes_ok
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Adds.writes_ok
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Sub.writes_ok
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Subs.writes_ok
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Add.writes_ok
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Adds.writes_ok
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Sub.writes_ok
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Subs.writes_ok
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Addhn.writes_ok
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Raddhn.writes_ok
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Rsubhn.writes_ok
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Subhn.writes_ok
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpVector.writes_ok
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpScalar.writes_ok
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Addv.writes_ok
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adr.writes_ok
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adrp.writes_ok
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESD.writes_ok
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESE.writes_ok
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESIMC.writes_ok
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESMC.writes_ok
  | and_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.And.writes_ok
  | ands_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Ands.writes_ok
  | eor_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Eor.writes_ok
  | orr_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Orr.writes_ok
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.And.writes_ok
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.BicReg.writes_ok
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.Orn.writes_ok
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.OrrReg.writes_ok
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.And.writes_ok
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Ands.writes_ok
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bic.writes_ok
  | bics_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bics.writes_ok
  | eon_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eon.writes_ok
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eor.writes_ok
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orn.writes_ok
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orr.writes_ok
  | asrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Asrv.writes_ok
  | lslv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lslv.writes_ok
  | lsrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lsrv.writes_ok
  | rorv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Rorv.writes_ok
  | autda_aarch64_instrs_integer_pac_autda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autda.writes_ok
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autdb.writes_ok
  | autia_aarch64_instrs_integer_pac_autia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autia.writes_ok
  | autia_aarch64_instrs_integer_pac_autia_hint, _, h
    => by cases h; exact Forms.System.Autia.writes_ok
  | autib_aarch64_instrs_integer_pac_autib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autib.writes_ok
  | autib_aarch64_instrs_integer_pac_autib_hint, _, h
    => by cases h; exact Forms.System.Autib.writes_ok
  | axflag_aarch64_instrs_integer_flags_axflag, _, h
    => by cases h; exact Forms.FlagManipulate.Axflag.writes_ok
  | b_uncond_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.B.writes_ok
  | bl_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.BL.writes_ok
  | b_cond_aarch64_instrs_branch_conditional_cond, _, h
    => by cases h; exact Forms.Branch.BCond.writes_ok
  | bc_cond_aarch64_instrs_branch_conditional_hinted, _, h
    => by cases h; exact Forms.Branch.BCCond.writes_ok
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, _, h
    => by cases h; exact Forms.Crypto.BCAX.writes_ok
  | bfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Bfm.writes_ok
  | sbfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Sbfm.writes_ok
  | ubfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Ubfm.writes_ok
  | bic_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.BicImm.writes_ok
  | movi_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Movi.writes_ok
  | mvni_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Mvni.writes_ok
  | orr_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.OrrImm.writes_ok
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bif.writes_ok
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bit.writes_ok
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bsl.writes_ok
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Eor.writes_ok
  | blr_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLR.writes_ok
  | blra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLRA.writes_ok
  | br_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BR.writes_ok
  | bra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BRA.writes_ok
  | ret_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RET.writes_ok
  | reta_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RETA.writes_ok
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint, _, h
    => by cases h; exact Forms.System.Brk.writes_ok
  | bti_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.BTI.writes_ok
  | chkfeat_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Chkfeat.writes_ok
  | clrbhb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Clrbhb.writes_ok
  | csdb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Csdb.writes_ok
  | dgh_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Dgh.writes_ok
  | esb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Esb.writes_ok
  | gcsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.GCSB.writes_ok
  | hint_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Hint.writes_ok
  | nop_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Nop.writes_ok
  | psb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Psb.writes_ok
  | sev_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sev.writes_ok
  | sevl_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sevl.writes_ok
  | tsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Tsb.writes_ok
  | wfe_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfe.writes_ok
  | wfi_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfi.writes_ok
  | yield_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Yield.writes_ok
  | cas_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CAS.writes_ok
  | casb_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASB.writes_ok
  | cash_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASH.writes_ok
  | cbnz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBNZ.writes_ok
  | cbz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBZ.writes_ok
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmnReg.writes_ok
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmpReg.writes_ok
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmnImm.writes_ok
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmpImm.writes_ok
  | cfinv_aarch64_instrs_integer_flags_cfinv, _, h
    => by cases h; exact Forms.FlagManipulate.Cfinv.writes_ok
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Cls.writes_ok
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Clz.writes_ok
  | cls_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Cls.writes_ok
  | clz_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Clz.writes_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZeroScalar.writes_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZero.writes_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZeroScalar.writes_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZero.writes_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZeroScalar.writes_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZero.writes_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZeroScalar.writes_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZero.writes_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqRegScalar.writes_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqReg.writes_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmtstScalar.writes_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmtst.writes_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeRegScalar.writes_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeReg.writes_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtRegScalar.writes_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtReg.writes_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhiScalar.writes_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhi.writes_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhsScalar.writes_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhs.writes_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZeroScalar.writes_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZero.writes_ok
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.Cssc.Cnt.writes_ok
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.VectorArithmetic.Cnt.writes_ok
  | crc32_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32.writes_ok
  | crc32c_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32c.writes_ok
  | csel_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csel.writes_ok
  | csinc_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinc.writes_ok
  | csinv_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinv.writes_ok
  | csneg_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csneg.writes_ok
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz, _, h
    => by cases h; exact Forms.Cssc.Ctz.writes_ok
  | dcps1_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps2_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps3_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dmb_aarch64_instrs_system_barriers_dmb, _, h => by cases h; exact Forms.System.Dmb.writes_ok
  | drps_aarch64_instrs_branch_unconditional_dret, _, h
    => by cases h; exact Forms.Branch.DRPS.writes_ok
  | dsb_aarch64_instrs_system_barriers_dsb, _, h => by cases h; exact Forms.System.Dsb.writes_ok
  | dsb_aarch64_instrs_system_barriers_dsb_nxs, _, h
    => by cases h; exact Forms.System.DsbNxs.writes_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, _, h
    => by cases h; exact Forms.VectorTransfer.DupScalar.writes_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, _, h
    => by cases h; exact Forms.VectorTransfer.DupVector.writes_ok
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, _, h
    => by cases h; exact Forms.VectorTransfer.DupGeneral.writes_ok
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, _, h
    => by cases h; exact Forms.Crypto.EOR3.writes_ok
  | eret_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERET.writes_ok
  | ereta_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERETA.writes_ok
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, _, h
    => by cases h; exact Forms.VectorPermute.Ext.writes_ok
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate, _, h
    => by cases h; exact Forms.Extract.Extr.writes_ok
  | fabs_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fabs.writes_ok
  | fmov_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fmov.writes_ok
  | fneg_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fneg.writes_ok
  | fccmp_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmp.writes_ok
  | fccmpe_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmpe.writes_ok
  | fcmp_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmp.writes_ok
  | fcmpe_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmpe.writes_ok
  | fcsel_float_aarch64_instrs_float_move_fp_select, _, h
    => by cases h; exact Forms.ScalarFP.Fcsel.writes_ok
  | fcvt_float_aarch64_instrs_float_convert_fp, _, h
    => by cases h; exact Forms.ScalarFP.Fcvt.writes_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfScalar.writes_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullScalar.writes_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfVector.writes_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullVector.writes_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfScalar.writes_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullScalar.writes_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfVector.writes_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullVector.writes_ok
  | fcvtas_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtas.writes_ok
  | fcvtau_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtau.writes_ok
  | fcvtms_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtms.writes_ok
  | fcvtmu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtmu.writes_ok
  | fcvtns_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtns.writes_ok
  | fcvtnu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtnu.writes_ok
  | fcvtps_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtps.writes_ok
  | fcvtpu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtpu.writes_ok
  | fcvtzs_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzs.writes_ok
  | fcvtzu_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzu.writes_ok
  | fjcvtzs_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fjcvtzs.writes_ok
  | fmov_float_gen_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.FmovGen.writes_ok
  | scvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Scvtf.writes_ok
  | ucvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Ucvtf.writes_ok
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtl.writes_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfScalar.writes_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullScalar.writes_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfVector.writes_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullVector.writes_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfScalar.writes_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullScalar.writes_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfVector.writes_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullVector.writes_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfScalar.writes_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullScalar.writes_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfVector.writes_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullVector.writes_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfScalar.writes_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullScalar.writes_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfVector.writes_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullVector.writes_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfScalar.writes_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullScalar.writes_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfVector.writes_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullVector.writes_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfScalar.writes_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullScalar.writes_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfVector.writes_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullVector.writes_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfScalar.writes_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullScalar.writes_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfVector.writes_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullVector.writes_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfScalar.writes_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullScalar.writes_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfVector.writes_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullVector.writes_ok
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtn.writes_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnScalar.writes_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnVector.writes_ok
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzs.writes_ok
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzu.writes_ok
  | scvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Scvtf.writes_ok
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Ucvtf.writes_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.writes_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.writes_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.writes_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.writes_ok
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi, _, h
    => by cases h; exact Forms.VectorLogical.FmovHalfImmediate.writes_ok
  | fmov_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.FmovImmediate.writes_ok
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm, _, h
    => by cases h; exact Forms.ScalarFP.FmovImm.writes_ok
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32x.writes_ok
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32z.writes_ok
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64x.writes_ok
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64z.writes_ok
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.writes_ok
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.writes_ok
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.writes_ok
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.writes_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.writes_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAVector.writes_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.writes_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIVector.writes_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.writes_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMVector.writes_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.writes_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNVector.writes_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.writes_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPVector.writes_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.writes_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXVector.writes_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.writes_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZVector.writes_ok
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintA.writes_ok
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintI.writes_ok
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintM.writes_ok
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintN.writes_ok
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintP.writes_ok
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintX.writes_ok
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintZ.writes_ok
  | hlt_aarch64_instrs_system_exceptions_debug_halt, _, h
    => by cases h; exact Forms.System.Hlt.writes_ok
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc, _, h
    => by cases h; exact Forms.System.Hvc.writes_ok
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsVector.writes_ok
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsGeneral.writes_ok
  | isb_aarch64_instrs_system_barriers_isb, _, h => by cases h; exact Forms.System.Isb.writes_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Lane.writes_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1LanePost.writes_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Replicate.writes_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1ReplicatePost.writes_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Lane.writes_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2LanePost.writes_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Replicate.writes_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2ReplicatePost.writes_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Lane.writes_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3LanePost.writes_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Replicate.writes_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3ReplicatePost.writes_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Lane.writes_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4LanePost.writes_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Replicate.writes_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4ReplicatePost.writes_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1Lane.writes_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1LanePost.writes_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2Lane.writes_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2LanePost.writes_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3Lane.writes_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3LanePost.writes_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4Lane.writes_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4LanePost.writes_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1.writes_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1MultiplePost.writes_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2.writes_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2MultiplePost.writes_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3.writes_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3MultiplePost.writes_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4.writes_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4MultiplePost.writes_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1.writes_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1MultiplePost.writes_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2.writes_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2MultiplePost.writes_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3.writes_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3MultiplePost.writes_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4.writes_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4MultiplePost.writes_ok
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc, _, h
    => by cases h; exact Forms.LoadStore.Ld64b.writes_ok
  | ldadd_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADD.writes_ok
  | ldaddb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDB.writes_ok
  | ldaddh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDH.writes_ok
  | ldclr_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLR.writes_ok
  | ldclrb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRB.writes_ok
  | ldclrh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRH.writes_ok
  | ldeor_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEOR.writes_ok
  | ldeorb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORB.writes_ok
  | ldeorh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORH.writes_ok
  | ldset_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSET.writes_ok
  | ldsetb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETB.writes_ok
  | ldseth_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETH.writes_ok
  | ldsmax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAX.writes_ok
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXB.writes_ok
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXH.writes_ok
  | ldsmin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMIN.writes_ok
  | ldsminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINB.writes_ok
  | ldsminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINH.writes_ok
  | ldumax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAX.writes_ok
  | ldumaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXB.writes_ok
  | ldumaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXH.writes_ok
  | ldumin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMIN.writes_ok
  | lduminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINB.writes_ok
  | lduminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINH.writes_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR.writes_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR_WB.writes_ok
  | ldaprb_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRB.writes_ok
  | ldaprh_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRH.writes_ok
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPUR.writes_ok
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURB.writes_ok
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURH.writes_ok
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSB.writes_ok
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSH.writes_ok
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSW.writes_ok
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLUR.writes_ok
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURB.writes_ok
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURH.writes_ok
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Ldapur.writes_ok
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Stlur.writes_ok
  | ldar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAR.writes_ok
  | ldarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARB.writes_ok
  | ldarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARH.writes_ok
  | ldlar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLAR.writes_ok
  | ldlarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARB.writes_ok
  | ldlarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARH.writes_ok
  | stllr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLR.writes_ok
  | stllrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRB.writes_ok
  | stllrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRH.writes_ok
  | stlr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR.writes_ok
  | stlr_aarch64_instrs_memory_ordered_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR_WB.writes_ok
  | stlrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRB.writes_ok
  | stlrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRH.writes_ok
  | ldaxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXP.writes_ok
  | ldxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXP.writes_ok
  | stlxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXP.writes_ok
  | stxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXP.writes_ok
  | ldaxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXR.writes_ok
  | ldaxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRB.writes_ok
  | ldaxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRH.writes_ok
  | ldxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXR.writes_ok
  | ldxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRB.writes_ok
  | ldxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRH.writes_ok
  | stlxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXR.writes_ok
  | stlxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRB.writes_ok
  | stlxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRH.writes_ok
  | stxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXR.writes_ok
  | stxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRB.writes_ok
  | stxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRH.writes_ok
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRP.writes_ok
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Ldnp.writes_ok
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Stnp.writes_ok
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Ldnp.writes_ok
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Stnp.writes_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPost.writes_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPre.writes_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.LdpOffset.writes_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPost.writes_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPre.writes_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.StpOffset.writes_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPost.writes_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPre.writes_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpOffset.writes_ok
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPost.writes_ok
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPre.writes_ok
  | ldpsw_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpswOffset.writes_ok
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPost.writes_ok
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPre.writes_ok
  | stp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.StpOffset.writes_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPost.writes_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPre.writes_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Ldr.writes_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPost.writes_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPre.writes_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Str.writes_ok
  | ldr_lit_gen_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrLit.writes_ok
  | ldrsw_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrswLit.writes_ok
  | prfm_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.PrfmLit.writes_ok
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, _, h
    => by cases h; exact Forms.SimdFpLiteral.writes_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPost.writes_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPre.writes_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrImmU.writes_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPost.writes_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPre.writes_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmU.writes_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPost.writes_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPre.writes_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmU.writes_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPost.writes_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPre.writes_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmU.writes_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPost.writes_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPre.writes_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmU.writes_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPost.writes_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPre.writes_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmU.writes_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPost.writes_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPre.writes_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrImmU.writes_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPost.writes_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPre.writes_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrbImmU.writes_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPost.writes_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPre.writes_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrhImmU.writes_ok
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrReg.writes_ok
  | ldrb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrbReg.writes_ok
  | ldrh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrhReg.writes_ok
  | ldrsb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrsbReg.writes_ok
  | ldrsh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrshReg.writes_ok
  | ldrsw_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrswReg.writes_ok
  | prfm_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.PrfmReg.writes_ok
  | str_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrReg.writes_ok
  | strb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrbReg.writes_ok
  | strh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrhReg.writes_ok
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Ldr.writes_ok
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Str.writes_ok
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac, _, h
    => by cases h; exact Forms.LoadStore.Ldra.writes_ok
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETP.writes_ok
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtr.writes_ok
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrb.writes_ok
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrh.writes_ok
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsb.writes_ok
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsh.writes_ok
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsw.writes_ok
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttr.writes_ok
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrb.writes_ok
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrh.writes_ok
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Ldur.writes_ok
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Stur.writes_ok
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldur.writes_ok
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurb.writes_ok
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurh.writes_ok
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursb.writes_ok
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursh.writes_ok
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursw.writes_ok
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Prfum.writes_ok
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Stur.writes_ok
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturb.writes_ok
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturh.writes_ok
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Madd.writes_ok
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Msub.writes_ok
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaVector.writes_ok
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsVector.writes_ok
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaElement.writes_ok
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsElement.writes_ok
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movk.writes_ok
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movn.writes_ok
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movz.writes_ok
  | mrs_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_reg_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_imm_aarch64_instrs_system_register_cpsr, _, h => nomatch h
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.MulVector.writes_ok
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.PmulVector.writes_ok
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MulElement.writes_ok
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, _, h
    => by cases h; exact Forms.VectorLogical.Not.writes_ok
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacda.writes_ok
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacdb.writes_ok
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src, _, h
    => by cases h; exact Forms.IntegerPac.Pacga.writes_ok
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacia.writes_ok
  | pacia_aarch64_instrs_integer_pac_pacia_hint, _, h
    => by cases h; exact Forms.System.PaciaHint.writes_ok
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacib.writes_ok
  | pacib_aarch64_instrs_integer_pac_pacib_hint, _, h
    => by cases h; exact Forms.System.PacibHint.writes_ok
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly, _, h
    => by cases h; exact Forms.Crypto.PMULL.writes_ok
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.PrfmImm.writes_ok
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, _, h
    => by cases h; exact Forms.Crypto.RAX1.writes_ok
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit, _, h
    => by cases h; exact Forms.VectorArithmetic.Rbit.writes_ok
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit, _, h
    => by cases h; exact Forms.Reversal.Rbit.writes_ok
  | rev_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev.writes_ok
  | rev16_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev16.writes_ok
  | rev32_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev32.writes_ok
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev16.writes_ok
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev32.writes_ok
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev64.writes_ok
  | rmif_aarch64_instrs_integer_flags_rmif, _, h
    => by cases h; exact Forms.FlagManipulate.Rmif.writes_ok
  | rprfm_reg_aarch64_instrs_memory_single_general_range, _, h
    => by cases h; exact Forms.LoadStore.Rprfm.writes_ok
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Rshrn.writes_ok
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Shrn.writes_ok
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabaVector.writes_ok
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdVector.writes_ok
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabaVector.writes_ok
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdVector.writes_ok
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabalVector.writes_ok
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdlVector.writes_ok
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabalVector.writes_ok
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdlVector.writes_ok
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Sadalp.writes_ok
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlp.writes_ok
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uadalp.writes_ok
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlp.writes_ok
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddl.writes_ok
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubl.writes_ok
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddl.writes_ok
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubl.writes_ok
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlv.writes_ok
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlv.writes_ok
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddw.writes_ok
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubw.writes_ok
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddw.writes_ok
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubw.writes_ok
  | sb_aarch64_instrs_system_barriers_sb, _, h => by cases h; exact Forms.System.Sb.writes_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.writes_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.writes_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.writes_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.writes_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.writes_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.writes_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.writes_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.writes_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.writes_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.writes_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.writes_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.writes_ok
  | sdiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Sdiv.writes_ok
  | udiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Udiv.writes_ok
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotVector.writes_ok
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotVector.writes_ok
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotElement.writes_ok
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotElement.writes_ok
  | setf_aarch64_instrs_integer_flags_setf, _, h
    => by cases h; exact Forms.FlagManipulate.Setf.writes_ok
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, _, h
    => by cases h; exact Forms.Crypto.SHA1C.writes_ok
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, _, h
    => by cases h; exact Forms.Crypto.SHA1H.writes_ok
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, _, h
    => by cases h; exact Forms.Crypto.SHA1M.writes_ok
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, _, h
    => by cases h; exact Forms.Crypto.SHA1P.writes_ok
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA1SU0.writes_ok
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA1SU1.writes_ok
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H.writes_ok
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H2.writes_ok
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA256SU0.writes_ok
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA256SU1.writes_ok
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, _, h
    => by cases h; exact Forms.Crypto.SHA512H.writes_ok
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, _, h
    => by cases h; exact Forms.Crypto.SHA512H2.writes_ok
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, _, h
    => by cases h; exact Forms.Crypto.SHA512SU0.writes_ok
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, _, h
    => by cases h; exact Forms.Crypto.SHA512SU1.writes_ok
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.ShaddVector.writes_ok
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.UhaddVector.writes_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlScalar.writes_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlVector.writes_ok
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift, _, h
    => by cases h; exact Forms.VectorArithmetic.Shll.writes_ok
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.ShsubVector.writes_ok
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.UhsubVector.writes_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliScalar.writes_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliVector.writes_ok
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW1.writes_ok
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW2.writes_ok
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, _, h
    => by cases h; exact Forms.Crypto.SM3SS1.writes_ok
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, _, h
    => by cases h; exact Forms.Crypto.SM3TT1A.writes_ok
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, _, h
    => by cases h; exact Forms.Crypto.SM3TT1B.writes_ok
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, _, h
    => by cases h; exact Forms.Crypto.SM3TT2A.writes_ok
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, _, h
    => by cases h; exact Forms.Crypto.SM3TT2B.writes_ok
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, _, h
    => by cases h; exact Forms.Crypto.SM4E.writes_ok
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, _, h
    => by cases h; exact Forms.Crypto.SM4EKEY.writes_ok
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Smaddl.writes_ok
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Smsubl.writes_ok
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Umaddl.writes_ok
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Umsubl.writes_ok
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg, _, h
    => by cases h; exact Forms.Cssc.Smax.writes_ok
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SmaxVector.writes_ok
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SminVector.writes_ok
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UmaxVector.writes_ok
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UminVector.writes_ok
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxp.writes_ok
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminp.writes_ok
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxp.writes_ok
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminp.writes_ok
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxv.writes_ok
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminv.writes_ok
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxv.writes_ok
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminv.writes_ok
  | smc_aarch64_instrs_system_exceptions_runtime_smc, _, h
    => by cases h; exact Forms.System.Smc.writes_ok
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg, _, h
    => by cases h; exact Forms.Cssc.Smin.writes_ok
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalVector.writes_ok
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslVector.writes_ok
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalVector.writes_ok
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslVector.writes_ok
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalElement.writes_ok
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslElement.writes_ok
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalElement.writes_ok
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslElement.writes_ok
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, _, h
    => by cases h; exact Forms.VectorTransfer.Smov.writes_ok
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Smulh.writes_ok
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Umulh.writes_ok
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullVector.writes_ok
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullVector.writes_ok
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullElement.writes_ok
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullElement.writes_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsScalar.writes_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsVector.writes_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegScalar.writes_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegVector.writes_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddScalar.writes_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddVector.writes_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddScalar.writes_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddVector.writes_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedScalar.writes_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedVector.writes_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedScalar.writes_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedVector.writes_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalScalar.writes_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalVector.writes_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslScalar.writes_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslVector.writes_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhScalar.writes_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhVector.writes_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhScalar.writes_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhVector.writes_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementScalar.writes_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementVector.writes_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementScalar.writes_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementVector.writes_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullScalar.writes_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullVector.writes_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedScalar.writes_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedVector.writes_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahScalar.writes_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahVector.writes_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshScalar.writes_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshVector.writes_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementScalar.writes_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementVector.writes_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementScalar.writes_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementVector.writes_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlScalar.writes_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlVector.writes_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlScalar.writes_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlVector.writes_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlScalar.writes_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlVector.writes_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlScalar.writes_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlVector.writes_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlScalar.writes_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlVector.writes_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlScalar.writes_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlVector.writes_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlScalar.writes_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlVector.writes_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshlScalar.writes_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushl.writes_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnScalar.writes_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnVector.writes_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnScalar.writes_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnVector.writes_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnScalar.writes_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnVector.writes_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnScalar.writes_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnVector.writes_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunScalar.writes_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunVector.writes_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunScalar.writes_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunVector.writes_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateScalar.writes_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateVector.writes_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateScalar.writes_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateVector.writes_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateScalar.writes_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateVector.writes_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubScalar.writes_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubVector.writes_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubScalar.writes_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubVector.writes_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnScalar.writes_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnVector.writes_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnScalar.writes_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnVector.writes_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunScalar.writes_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunVector.writes_ok
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.SrhaddVector.writes_ok
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.UrhaddVector.writes_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriScalar.writes_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriVector.writes_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrScalar.writes_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrVector.writes_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraScalar.writes_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraVector.writes_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrScalar.writes_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrVector.writes_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraScalar.writes_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraVector.writes_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrScalar.writes_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrVector.writes_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraScalar.writes_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraVector.writes_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrScalar.writes_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrVector.writes_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraScalar.writes_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraVector.writes_ok
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Sshll.writes_ok
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushll.writes_ok
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b, _, h
    => by cases h; exact Forms.LoadStore.St64b.writes_ok
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv, _, h
    => by cases h; exact Forms.LoadStore.St64bv.writes_ok
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0, _, h
    => by cases h; exact Forms.LoadStore.St64bv0.writes_ok
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress, _, h
    => by cases h; exact Forms.SubtractPointer.Subp.writes_ok
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, _, h
    => by cases h; exact Forms.SubtractPointer.Subps.writes_ok
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SudotElement.writes_ok
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotElement.writes_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddScalar.writes_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddVector.writes_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddScalar.writes_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddVector.writes_ok
  | svc_aarch64_instrs_system_exceptions_runtime_svc, _, h
    => by cases h; exact Forms.System.Svc.writes_ok
  | swp_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWP.writes_ok
  | swpb_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPB.writes_ok
  | swph_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPH.writes_ok
  | swpp_aarch64_instrs_memory_atomicops_swp_128, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPP.writes_ok
  | sys_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysl_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysp_aarch64_instrs_system_sysops_128, _, h => nomatch h
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbl.writes_ok
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbx.writes_ok
  | tbnz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBNZ.writes_ok
  | tbz_aarch64_instrs_branch_conditional_test, _, h => by cases h; exact Forms.Branch.TBZ.writes_ok
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn1.writes_ok
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn2.writes_ok
  | udf_perm_undef_aarch64_instrs_udf, _, h => by cases h; exact Forms.System.Udf.writes_ok
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg, _, h
    => by cases h; exact Forms.Cssc.Umax.writes_ok
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg, _, h
    => by cases h; exact Forms.Cssc.Umin.writes_ok
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, _, h
    => by cases h; exact Forms.VectorTransfer.Umov.writes_ok
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Urecpe.writes_ok
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Ursqrte.writes_ok
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp1.writes_ok
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp2.writes_ok
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, h => nomatch h
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, h => nomatch h
  | xaflag_aarch64_instrs_integer_flags_xaflag, _, h
    => by cases h; exact Forms.FlagManipulate.Xaflag.writes_ok
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, _, h
    => by cases h; exact Forms.Crypto.XAR.writes_ok
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Xpac.writes_ok
  | xpac_aarch64_instrs_integer_pac_strip_hint, _, h
    => by cases h; exact Forms.System.XpacHint.writes_ok
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat, _, h
    => by cases h; exact Forms.VectorArithmetic.Xtn.writes_ok
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip1.writes_ok
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip2.writes_ok
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Smmla.writes_ok
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Ummla.writes_ok
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Usmmla.writes_ok
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotVector.writes_ok
  | CNTD_R_S__, _, h => by cases h; exact Forms.Sve.Cntd.writes_ok
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fadd.writes_ok
  | fdiv_float_aarch64_instrs_float_arithmetic_div, _, h
    => by cases h; exact Forms.ScalarFP.Fdiv.writes_ok
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fmadd.writes_ok
  | fmax_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmax.writes_ok
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmaxnm.writes_ok
  | fmin_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmin.writes_ok
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fminnm.writes_ok
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fmsub.writes_ok
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.Fmul.writes_ok
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmadd.writes_ok
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmsub.writes_ok
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmul.writes_ok
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary, _, h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fsub.writes_ok

end IsaWitness.Forms
end
