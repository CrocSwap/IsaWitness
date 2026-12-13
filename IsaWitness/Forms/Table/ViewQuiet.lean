module
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Cycle.Interface.S3.Calls
public import IsaWitness.Forms.AddSubCarry.ViewQuiet0
public import IsaWitness.Forms.AddSubExtend.ViewQuiet0
public import IsaWitness.Forms.AddSubImm.ViewQuiet0
public import IsaWitness.Forms.AddSubShift.ViewQuiet0
public import IsaWitness.Forms.AddressRelative.ViewQuiet0
public import IsaWitness.Forms.Bitfield.ViewQuiet0
public import IsaWitness.Forms.Branch.ViewQuiet0_0
public import IsaWitness.Forms.Branch.ViewQuiet0_1
public import IsaWitness.Forms.Conditional.ViewQuiet0
public import IsaWitness.Forms.Crc.ViewQuiet0
public import IsaWitness.Forms.Crypto.ViewQuiet0_0
public import IsaWitness.Forms.Crypto.ViewQuiet0_1
public import IsaWitness.Forms.Crypto.ViewQuiet0_2
public import IsaWitness.Forms.Cssc.ViewQuiet0
public import IsaWitness.Forms.Divide.ViewQuiet0
public import IsaWitness.Forms.Extract.ViewQuiet0
public import IsaWitness.Forms.FlagManipulate.ViewQuiet0
public import IsaWitness.Forms.IntegerPac.ViewQuiet0
public import IsaWitness.Forms.LeadingCount.ViewQuiet0
public import IsaWitness.Forms.LoadStore.ViewQuiet0_0
public import IsaWitness.Forms.LoadStore.ViewQuiet0_1
public import IsaWitness.Forms.LoadStore.ViewQuiet0_2
public import IsaWitness.Forms.LoadStore.ViewQuiet0_3
public import IsaWitness.Forms.LoadStore.ViewQuiet0_4
public import IsaWitness.Forms.LoadStore.ViewQuiet0_5
public import IsaWitness.Forms.LoadStore.ViewQuiet0_6
public import IsaWitness.Forms.LoadStore.ViewQuiet0_7
public import IsaWitness.Forms.LoadStore.ViewQuiet1_0
public import IsaWitness.Forms.LoadStore.ViewQuiet1_1
public import IsaWitness.Forms.LoadStore.ViewQuiet1_2
public import IsaWitness.Forms.LoadStore.ViewQuiet1_3
public import IsaWitness.Forms.LoadStore.ViewQuiet1_4
public import IsaWitness.Forms.LogicalImm.ViewQuiet0
public import IsaWitness.Forms.LogicalShift.ViewQuiet0
public import IsaWitness.Forms.MoveWide.ViewQuiet0
public import IsaWitness.Forms.Multiply.ViewQuiet0
public import IsaWitness.Forms.MultiplySubLong.ViewQuiet0
public import IsaWitness.Forms.Reversal.ViewQuiet0
public import IsaWitness.Forms.ScalarFP.ViewQuiet0_0
public import IsaWitness.Forms.ScalarFP.ViewQuiet0_1
public import IsaWitness.Forms.ScalarFP.ViewQuiet0_2
public import IsaWitness.Forms.ScalarFP.ViewQuiet0_3
public import IsaWitness.Forms.ScalarFP.ViewQuiet0_4
public import IsaWitness.Forms.ScalarFP.ViewQuiet0_5
public import IsaWitness.Forms.ScalarFP.ViewQuiet0_6
public import IsaWitness.Forms.ScalarFP.ViewQuiet0_7
public import IsaWitness.Forms.ScalarFP.ViewQuiet1_0
public import IsaWitness.Forms.ScalarFP.ViewQuiet1_1
public import IsaWitness.Forms.ScalarFP.ViewQuiet1_2
public import IsaWitness.Forms.ScalarFP.ViewQuiet1_3
public import IsaWitness.Forms.SimdFpImmediate.ViewQuiet0
public import IsaWitness.Forms.SimdFpLiteral.ViewQuiet0
public import IsaWitness.Forms.SimdFpOrdered.ViewQuiet0
public import IsaWitness.Forms.SimdFpPair.ViewQuiet0
public import IsaWitness.Forms.SimdFpRegister.ViewQuiet0
public import IsaWitness.Forms.SimdFpUnsigned.ViewQuiet0
public import IsaWitness.Forms.SimdStructure.ViewQuiet0_0
public import IsaWitness.Forms.SimdStructure.ViewQuiet0_1
public import IsaWitness.Forms.SimdStructure.ViewQuiet0_2
public import IsaWitness.Forms.SimdStructure.ViewQuiet0_3
public import IsaWitness.Forms.SubtractPointer.ViewQuiet0
public import IsaWitness.Forms.Sve.ViewQuiet0
public import IsaWitness.Forms.System.ViewQuiet0_0
public import IsaWitness.Forms.System.ViewQuiet0_1
public import IsaWitness.Forms.System.ViewQuiet0_2
public import IsaWitness.Forms.VariableShift.ViewQuiet0
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet0_0
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet0_1
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet0_2
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet0_3
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet0_4
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet0_5
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet0_6
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet0_7
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet1_0
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet1_1
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet1_2
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet1_3
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet1_4
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet1_5
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet1_6
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet1_7
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet2_0
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet2_1
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet2_2
public import IsaWitness.Forms.VectorArithmetic.ViewQuiet2_3
public import IsaWitness.Forms.VectorLogical.ViewQuiet0_0
public import IsaWitness.Forms.VectorLogical.ViewQuiet0_1
public import IsaWitness.Forms.VectorPermute.ViewQuiet0
public import IsaWitness.Forms.VectorTransfer.ViewQuiet0

/-! Dispatch of the per-form view-quiet facts over `Export.data` (gen_vq_table.py, D869). -/

public section
set_option autoImplicit false
namespace IsaWitness.Forms
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Impl

open Form in
theorem Export.viewQuiet_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.AllProgs (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)
  | abs_aarch64_instrs_integer_arithmetic_unary_abs, _, h
    => by cases h; exact Forms.Cssc.Abs.viewQuiet_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsScalar.viewQuiet_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsVector.viewQuiet_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegScalar.viewQuiet_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegVector.viewQuiet_ok
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adc.viewQuiet_ok
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adcs.viewQuiet_ok
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbc.viewQuiet_ok
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbcs.viewQuiet_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddScalar.viewQuiet_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddVector.viewQuiet_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubScalar.viewQuiet_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubVector.viewQuiet_ok
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Add.viewQuiet_ok
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Adds.viewQuiet_ok
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Sub.viewQuiet_ok
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Subs.viewQuiet_ok
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Add.viewQuiet_ok
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Adds.viewQuiet_ok
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Sub.viewQuiet_ok
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Subs.viewQuiet_ok
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Add.viewQuiet_ok
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Adds.viewQuiet_ok
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Sub.viewQuiet_ok
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Subs.viewQuiet_ok
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Addhn.viewQuiet_ok
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Raddhn.viewQuiet_ok
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Rsubhn.viewQuiet_ok
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Subhn.viewQuiet_ok
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpVector.viewQuiet_ok
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpScalar.viewQuiet_ok
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Addv.viewQuiet_ok
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adr.viewQuiet_ok
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adrp.viewQuiet_ok
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESD.viewQuiet_ok
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESE.viewQuiet_ok
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESIMC.viewQuiet_ok
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESMC.viewQuiet_ok
  | and_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.And.viewQuiet_ok
  | ands_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Ands.viewQuiet_ok
  | eor_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Eor.viewQuiet_ok
  | orr_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Orr.viewQuiet_ok
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.And.viewQuiet_ok
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.BicReg.viewQuiet_ok
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.Orn.viewQuiet_ok
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.OrrReg.viewQuiet_ok
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.And.viewQuiet_ok
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Ands.viewQuiet_ok
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bic.viewQuiet_ok
  | bics_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bics.viewQuiet_ok
  | eon_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eon.viewQuiet_ok
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eor.viewQuiet_ok
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orn.viewQuiet_ok
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orr.viewQuiet_ok
  | asrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Asrv.viewQuiet_ok
  | lslv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lslv.viewQuiet_ok
  | lsrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lsrv.viewQuiet_ok
  | rorv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Rorv.viewQuiet_ok
  | autda_aarch64_instrs_integer_pac_autda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autda.viewQuiet_ok
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autdb.viewQuiet_ok
  | autia_aarch64_instrs_integer_pac_autia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autia.viewQuiet_ok
  | autia_aarch64_instrs_integer_pac_autia_hint, _, h
    => by cases h; exact Forms.System.Autia.viewQuiet_ok
  | autib_aarch64_instrs_integer_pac_autib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autib.viewQuiet_ok
  | autib_aarch64_instrs_integer_pac_autib_hint, _, h
    => by cases h; exact Forms.System.Autib.viewQuiet_ok
  | axflag_aarch64_instrs_integer_flags_axflag, _, h
    => by cases h; exact Forms.FlagManipulate.Axflag.viewQuiet_ok
  | b_uncond_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.B.viewQuiet_ok
  | bl_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.BL.viewQuiet_ok
  | b_cond_aarch64_instrs_branch_conditional_cond, _, h
    => by cases h; exact Forms.Branch.BCond.viewQuiet_ok
  | bc_cond_aarch64_instrs_branch_conditional_hinted, _, h
    => by cases h; exact Forms.Branch.BCCond.viewQuiet_ok
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, _, h
    => by cases h; exact Forms.Crypto.BCAX.viewQuiet_ok
  | bfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Bfm.viewQuiet_ok
  | sbfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Sbfm.viewQuiet_ok
  | ubfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Ubfm.viewQuiet_ok
  | bic_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.BicImm.viewQuiet_ok
  | movi_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Movi.viewQuiet_ok
  | mvni_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Mvni.viewQuiet_ok
  | orr_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.OrrImm.viewQuiet_ok
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bif.viewQuiet_ok
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bit.viewQuiet_ok
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bsl.viewQuiet_ok
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Eor.viewQuiet_ok
  | blr_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLR.viewQuiet_ok
  | blra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLRA.viewQuiet_ok
  | br_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BR.viewQuiet_ok
  | bra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BRA.viewQuiet_ok
  | ret_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RET.viewQuiet_ok
  | reta_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RETA.viewQuiet_ok
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint, _, h
    => by cases h; exact Forms.System.Brk.viewQuiet_ok
  | bti_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.BTI.viewQuiet_ok
  | chkfeat_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Chkfeat.viewQuiet_ok
  | clrbhb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Clrbhb.viewQuiet_ok
  | csdb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Csdb.viewQuiet_ok
  | dgh_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Dgh.viewQuiet_ok
  | esb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Esb.viewQuiet_ok
  | gcsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.GCSB.viewQuiet_ok
  | hint_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Hint.viewQuiet_ok
  | nop_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Nop.viewQuiet_ok
  | psb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Psb.viewQuiet_ok
  | sev_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sev.viewQuiet_ok
  | sevl_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sevl.viewQuiet_ok
  | tsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Tsb.viewQuiet_ok
  | wfe_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfe.viewQuiet_ok
  | wfi_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfi.viewQuiet_ok
  | yield_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Yield.viewQuiet_ok
  | cas_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CAS.viewQuiet_ok
  | casb_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASB.viewQuiet_ok
  | cash_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASH.viewQuiet_ok
  | cbnz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBNZ.viewQuiet_ok
  | cbz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBZ.viewQuiet_ok
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmnReg.viewQuiet_ok
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmpReg.viewQuiet_ok
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmnImm.viewQuiet_ok
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmpImm.viewQuiet_ok
  | cfinv_aarch64_instrs_integer_flags_cfinv, _, h
    => by cases h; exact Forms.FlagManipulate.Cfinv.viewQuiet_ok
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Cls.viewQuiet_ok
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Clz.viewQuiet_ok
  | cls_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Cls.viewQuiet_ok
  | clz_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Clz.viewQuiet_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZeroScalar.viewQuiet_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZero.viewQuiet_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZeroScalar.viewQuiet_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZero.viewQuiet_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZeroScalar.viewQuiet_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZero.viewQuiet_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZeroScalar.viewQuiet_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZero.viewQuiet_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqRegScalar.viewQuiet_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqReg.viewQuiet_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmtstScalar.viewQuiet_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmtst.viewQuiet_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeRegScalar.viewQuiet_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeReg.viewQuiet_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtRegScalar.viewQuiet_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtReg.viewQuiet_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhiScalar.viewQuiet_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhi.viewQuiet_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhsScalar.viewQuiet_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhs.viewQuiet_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZeroScalar.viewQuiet_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZero.viewQuiet_ok
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.Cssc.Cnt.viewQuiet_ok
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.VectorArithmetic.Cnt.viewQuiet_ok
  | crc32_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32.viewQuiet_ok
  | crc32c_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32c.viewQuiet_ok
  | csel_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csel.viewQuiet_ok
  | csinc_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinc.viewQuiet_ok
  | csinv_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinv.viewQuiet_ok
  | csneg_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csneg.viewQuiet_ok
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz, _, h
    => by cases h; exact Forms.Cssc.Ctz.viewQuiet_ok
  | dcps1_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps2_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps3_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dmb_aarch64_instrs_system_barriers_dmb, _, h => by cases h; exact Forms.System.Dmb.viewQuiet_ok
  | drps_aarch64_instrs_branch_unconditional_dret, _, h
    => by cases h; exact Forms.Branch.DRPS.viewQuiet_ok
  | dsb_aarch64_instrs_system_barriers_dsb, _, h => by cases h; exact Forms.System.Dsb.viewQuiet_ok
  | dsb_aarch64_instrs_system_barriers_dsb_nxs, _, h
    => by cases h; exact Forms.System.DsbNxs.viewQuiet_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, _, h
    => by cases h; exact Forms.VectorTransfer.DupScalar.viewQuiet_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, _, h
    => by cases h; exact Forms.VectorTransfer.DupVector.viewQuiet_ok
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, _, h
    => by cases h; exact Forms.VectorTransfer.DupGeneral.viewQuiet_ok
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, _, h
    => by cases h; exact Forms.Crypto.EOR3.viewQuiet_ok
  | eret_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERET.viewQuiet_ok
  | ereta_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERETA.viewQuiet_ok
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, _, h
    => by cases h; exact Forms.VectorPermute.Ext.viewQuiet_ok
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate, _, h
    => by cases h; exact Forms.Extract.Extr.viewQuiet_ok
  | fabs_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fabs.viewQuiet_ok
  | fmov_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fmov.viewQuiet_ok
  | fneg_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fneg.viewQuiet_ok
  | fccmp_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmp.viewQuiet_ok
  | fccmpe_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmpe.viewQuiet_ok
  | fcmp_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmp.viewQuiet_ok
  | fcmpe_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmpe.viewQuiet_ok
  | fcsel_float_aarch64_instrs_float_move_fp_select, _, h
    => by cases h; exact Forms.ScalarFP.Fcsel.viewQuiet_ok
  | fcvt_float_aarch64_instrs_float_convert_fp, _, h
    => by cases h; exact Forms.ScalarFP.Fcvt.viewQuiet_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfScalar.viewQuiet_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullScalar.viewQuiet_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfVector.viewQuiet_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullVector.viewQuiet_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfScalar.viewQuiet_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullScalar.viewQuiet_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfVector.viewQuiet_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullVector.viewQuiet_ok
  | fcvtas_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtas.viewQuiet_ok
  | fcvtau_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtau.viewQuiet_ok
  | fcvtms_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtms.viewQuiet_ok
  | fcvtmu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtmu.viewQuiet_ok
  | fcvtns_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtns.viewQuiet_ok
  | fcvtnu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtnu.viewQuiet_ok
  | fcvtps_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtps.viewQuiet_ok
  | fcvtpu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtpu.viewQuiet_ok
  | fcvtzs_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzs.viewQuiet_ok
  | fcvtzu_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzu.viewQuiet_ok
  | fjcvtzs_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fjcvtzs.viewQuiet_ok
  | fmov_float_gen_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.FmovGen.viewQuiet_ok
  | scvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Scvtf.viewQuiet_ok
  | ucvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Ucvtf.viewQuiet_ok
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtl.viewQuiet_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfScalar.viewQuiet_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullScalar.viewQuiet_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfVector.viewQuiet_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullVector.viewQuiet_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfScalar.viewQuiet_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullScalar.viewQuiet_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfVector.viewQuiet_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullVector.viewQuiet_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfScalar.viewQuiet_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullScalar.viewQuiet_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfVector.viewQuiet_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullVector.viewQuiet_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfScalar.viewQuiet_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullScalar.viewQuiet_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfVector.viewQuiet_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullVector.viewQuiet_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfScalar.viewQuiet_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullScalar.viewQuiet_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfVector.viewQuiet_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullVector.viewQuiet_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfScalar.viewQuiet_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullScalar.viewQuiet_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfVector.viewQuiet_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullVector.viewQuiet_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfScalar.viewQuiet_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullScalar.viewQuiet_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfVector.viewQuiet_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullVector.viewQuiet_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfScalar.viewQuiet_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullScalar.viewQuiet_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfVector.viewQuiet_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullVector.viewQuiet_ok
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtn.viewQuiet_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnScalar.viewQuiet_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnVector.viewQuiet_ok
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzs.viewQuiet_ok
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzu.viewQuiet_ok
  | scvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Scvtf.viewQuiet_ok
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Ucvtf.viewQuiet_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.viewQuiet_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.viewQuiet_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.viewQuiet_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.viewQuiet_ok
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi, _, h
    => by cases h; exact Forms.VectorLogical.FmovHalfImmediate.viewQuiet_ok
  | fmov_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.FmovImmediate.viewQuiet_ok
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm, _, h
    => by cases h; exact Forms.ScalarFP.FmovImm.viewQuiet_ok
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32x.viewQuiet_ok
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32z.viewQuiet_ok
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64x.viewQuiet_ok
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64z.viewQuiet_ok
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.viewQuiet_ok
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.viewQuiet_ok
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.viewQuiet_ok
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.viewQuiet_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.viewQuiet_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAVector.viewQuiet_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.viewQuiet_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIVector.viewQuiet_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.viewQuiet_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMVector.viewQuiet_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.viewQuiet_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNVector.viewQuiet_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.viewQuiet_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPVector.viewQuiet_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.viewQuiet_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXVector.viewQuiet_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.viewQuiet_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZVector.viewQuiet_ok
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintA.viewQuiet_ok
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintI.viewQuiet_ok
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintM.viewQuiet_ok
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintN.viewQuiet_ok
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintP.viewQuiet_ok
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintX.viewQuiet_ok
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintZ.viewQuiet_ok
  | hlt_aarch64_instrs_system_exceptions_debug_halt, _, h
    => by cases h; exact Forms.System.Hlt.viewQuiet_ok
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc, _, h
    => by cases h; exact Forms.System.Hvc.viewQuiet_ok
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsVector.viewQuiet_ok
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsGeneral.viewQuiet_ok
  | isb_aarch64_instrs_system_barriers_isb, _, h => by cases h; exact Forms.System.Isb.viewQuiet_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Lane.viewQuiet_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1LanePost.viewQuiet_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Replicate.viewQuiet_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1ReplicatePost.viewQuiet_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Lane.viewQuiet_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2LanePost.viewQuiet_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Replicate.viewQuiet_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2ReplicatePost.viewQuiet_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Lane.viewQuiet_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3LanePost.viewQuiet_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Replicate.viewQuiet_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3ReplicatePost.viewQuiet_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Lane.viewQuiet_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4LanePost.viewQuiet_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Replicate.viewQuiet_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4ReplicatePost.viewQuiet_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1Lane.viewQuiet_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1LanePost.viewQuiet_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2Lane.viewQuiet_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2LanePost.viewQuiet_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3Lane.viewQuiet_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3LanePost.viewQuiet_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4Lane.viewQuiet_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4LanePost.viewQuiet_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1.viewQuiet_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1MultiplePost.viewQuiet_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2.viewQuiet_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2MultiplePost.viewQuiet_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3.viewQuiet_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3MultiplePost.viewQuiet_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4.viewQuiet_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4MultiplePost.viewQuiet_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1.viewQuiet_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1MultiplePost.viewQuiet_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2.viewQuiet_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2MultiplePost.viewQuiet_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3.viewQuiet_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3MultiplePost.viewQuiet_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4.viewQuiet_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4MultiplePost.viewQuiet_ok
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc, _, h
    => by cases h; exact Forms.LoadStore.Ld64b.viewQuiet_ok
  | ldadd_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADD.viewQuiet_ok
  | ldaddb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDB.viewQuiet_ok
  | ldaddh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDH.viewQuiet_ok
  | ldclr_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLR.viewQuiet_ok
  | ldclrb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRB.viewQuiet_ok
  | ldclrh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRH.viewQuiet_ok
  | ldeor_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEOR.viewQuiet_ok
  | ldeorb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORB.viewQuiet_ok
  | ldeorh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORH.viewQuiet_ok
  | ldset_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSET.viewQuiet_ok
  | ldsetb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETB.viewQuiet_ok
  | ldseth_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETH.viewQuiet_ok
  | ldsmax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAX.viewQuiet_ok
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXB.viewQuiet_ok
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXH.viewQuiet_ok
  | ldsmin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMIN.viewQuiet_ok
  | ldsminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINB.viewQuiet_ok
  | ldsminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINH.viewQuiet_ok
  | ldumax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAX.viewQuiet_ok
  | ldumaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXB.viewQuiet_ok
  | ldumaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXH.viewQuiet_ok
  | ldumin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMIN.viewQuiet_ok
  | lduminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINB.viewQuiet_ok
  | lduminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINH.viewQuiet_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR.viewQuiet_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR_WB.viewQuiet_ok
  | ldaprb_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRB.viewQuiet_ok
  | ldaprh_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRH.viewQuiet_ok
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPUR.viewQuiet_ok
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURB.viewQuiet_ok
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURH.viewQuiet_ok
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSB.viewQuiet_ok
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSH.viewQuiet_ok
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSW.viewQuiet_ok
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLUR.viewQuiet_ok
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURB.viewQuiet_ok
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURH.viewQuiet_ok
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Ldapur.viewQuiet_ok
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Stlur.viewQuiet_ok
  | ldar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAR.viewQuiet_ok
  | ldarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARB.viewQuiet_ok
  | ldarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARH.viewQuiet_ok
  | ldlar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLAR.viewQuiet_ok
  | ldlarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARB.viewQuiet_ok
  | ldlarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARH.viewQuiet_ok
  | stllr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLR.viewQuiet_ok
  | stllrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRB.viewQuiet_ok
  | stllrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRH.viewQuiet_ok
  | stlr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR.viewQuiet_ok
  | stlr_aarch64_instrs_memory_ordered_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR_WB.viewQuiet_ok
  | stlrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRB.viewQuiet_ok
  | stlrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRH.viewQuiet_ok
  | ldaxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXP.viewQuiet_ok
  | ldxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXP.viewQuiet_ok
  | stlxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXP.viewQuiet_ok
  | stxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXP.viewQuiet_ok
  | ldaxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXR.viewQuiet_ok
  | ldaxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRB.viewQuiet_ok
  | ldaxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRH.viewQuiet_ok
  | ldxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXR.viewQuiet_ok
  | ldxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRB.viewQuiet_ok
  | ldxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRH.viewQuiet_ok
  | stlxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXR.viewQuiet_ok
  | stlxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRB.viewQuiet_ok
  | stlxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRH.viewQuiet_ok
  | stxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXR.viewQuiet_ok
  | stxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRB.viewQuiet_ok
  | stxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRH.viewQuiet_ok
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRP.viewQuiet_ok
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Ldnp.viewQuiet_ok
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Stnp.viewQuiet_ok
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Ldnp.viewQuiet_ok
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Stnp.viewQuiet_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPost.viewQuiet_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPre.viewQuiet_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.LdpOffset.viewQuiet_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPost.viewQuiet_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPre.viewQuiet_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.StpOffset.viewQuiet_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPost.viewQuiet_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPre.viewQuiet_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpOffset.viewQuiet_ok
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPost.viewQuiet_ok
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPre.viewQuiet_ok
  | ldpsw_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpswOffset.viewQuiet_ok
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPost.viewQuiet_ok
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPre.viewQuiet_ok
  | stp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.StpOffset.viewQuiet_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPost.viewQuiet_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPre.viewQuiet_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Ldr.viewQuiet_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPost.viewQuiet_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPre.viewQuiet_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Str.viewQuiet_ok
  | ldr_lit_gen_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrLit.viewQuiet_ok
  | ldrsw_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrswLit.viewQuiet_ok
  | prfm_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.PrfmLit.viewQuiet_ok
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, _, h
    => by cases h; exact Forms.SimdFpLiteral.viewQuiet_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPost.viewQuiet_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPre.viewQuiet_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrImmU.viewQuiet_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPost.viewQuiet_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPre.viewQuiet_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmU.viewQuiet_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPost.viewQuiet_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPre.viewQuiet_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmU.viewQuiet_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPost.viewQuiet_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPre.viewQuiet_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmU.viewQuiet_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPost.viewQuiet_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPre.viewQuiet_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmU.viewQuiet_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPost.viewQuiet_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPre.viewQuiet_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmU.viewQuiet_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPost.viewQuiet_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPre.viewQuiet_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrImmU.viewQuiet_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPost.viewQuiet_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPre.viewQuiet_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrbImmU.viewQuiet_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPost.viewQuiet_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPre.viewQuiet_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrhImmU.viewQuiet_ok
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrReg.viewQuiet_ok
  | ldrb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrbReg.viewQuiet_ok
  | ldrh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrhReg.viewQuiet_ok
  | ldrsb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrsbReg.viewQuiet_ok
  | ldrsh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrshReg.viewQuiet_ok
  | ldrsw_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrswReg.viewQuiet_ok
  | prfm_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.PrfmReg.viewQuiet_ok
  | str_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrReg.viewQuiet_ok
  | strb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrbReg.viewQuiet_ok
  | strh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrhReg.viewQuiet_ok
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Ldr.viewQuiet_ok
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Str.viewQuiet_ok
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac, _, h
    => by cases h; exact Forms.LoadStore.Ldra.viewQuiet_ok
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETP.viewQuiet_ok
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtr.viewQuiet_ok
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrb.viewQuiet_ok
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrh.viewQuiet_ok
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsb.viewQuiet_ok
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsh.viewQuiet_ok
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsw.viewQuiet_ok
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttr.viewQuiet_ok
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrb.viewQuiet_ok
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrh.viewQuiet_ok
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Ldur.viewQuiet_ok
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Stur.viewQuiet_ok
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldur.viewQuiet_ok
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurb.viewQuiet_ok
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurh.viewQuiet_ok
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursb.viewQuiet_ok
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursh.viewQuiet_ok
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursw.viewQuiet_ok
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Prfum.viewQuiet_ok
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Stur.viewQuiet_ok
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturb.viewQuiet_ok
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturh.viewQuiet_ok
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Madd.viewQuiet_ok
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Msub.viewQuiet_ok
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaVector.viewQuiet_ok
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsVector.viewQuiet_ok
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaElement.viewQuiet_ok
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsElement.viewQuiet_ok
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movk.viewQuiet_ok
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movn.viewQuiet_ok
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movz.viewQuiet_ok
  | mrs_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_reg_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_imm_aarch64_instrs_system_register_cpsr, _, h => nomatch h
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.MulVector.viewQuiet_ok
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.PmulVector.viewQuiet_ok
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MulElement.viewQuiet_ok
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, _, h
    => by cases h; exact Forms.VectorLogical.Not.viewQuiet_ok
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacda.viewQuiet_ok
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacdb.viewQuiet_ok
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src, _, h
    => by cases h; exact Forms.IntegerPac.Pacga.viewQuiet_ok
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacia.viewQuiet_ok
  | pacia_aarch64_instrs_integer_pac_pacia_hint, _, h
    => by cases h; exact Forms.System.PaciaHint.viewQuiet_ok
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacib.viewQuiet_ok
  | pacib_aarch64_instrs_integer_pac_pacib_hint, _, h
    => by cases h; exact Forms.System.PacibHint.viewQuiet_ok
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly, _, h
    => by cases h; exact Forms.Crypto.PMULL.viewQuiet_ok
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.PrfmImm.viewQuiet_ok
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, _, h
    => by cases h; exact Forms.Crypto.RAX1.viewQuiet_ok
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit, _, h
    => by cases h; exact Forms.VectorArithmetic.Rbit.viewQuiet_ok
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit, _, h
    => by cases h; exact Forms.Reversal.Rbit.viewQuiet_ok
  | rev_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev.viewQuiet_ok
  | rev16_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev16.viewQuiet_ok
  | rev32_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev32.viewQuiet_ok
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev16.viewQuiet_ok
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev32.viewQuiet_ok
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev64.viewQuiet_ok
  | rmif_aarch64_instrs_integer_flags_rmif, _, h
    => by cases h; exact Forms.FlagManipulate.Rmif.viewQuiet_ok
  | rprfm_reg_aarch64_instrs_memory_single_general_range, _, h
    => by cases h; exact Forms.LoadStore.Rprfm.viewQuiet_ok
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Rshrn.viewQuiet_ok
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Shrn.viewQuiet_ok
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabaVector.viewQuiet_ok
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdVector.viewQuiet_ok
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabaVector.viewQuiet_ok
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdVector.viewQuiet_ok
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabalVector.viewQuiet_ok
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdlVector.viewQuiet_ok
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabalVector.viewQuiet_ok
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdlVector.viewQuiet_ok
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Sadalp.viewQuiet_ok
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlp.viewQuiet_ok
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uadalp.viewQuiet_ok
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlp.viewQuiet_ok
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddl.viewQuiet_ok
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubl.viewQuiet_ok
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddl.viewQuiet_ok
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubl.viewQuiet_ok
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlv.viewQuiet_ok
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlv.viewQuiet_ok
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddw.viewQuiet_ok
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubw.viewQuiet_ok
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddw.viewQuiet_ok
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubw.viewQuiet_ok
  | sb_aarch64_instrs_system_barriers_sb, _, h => by cases h; exact Forms.System.Sb.viewQuiet_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.viewQuiet_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.viewQuiet_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.viewQuiet_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.viewQuiet_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.viewQuiet_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.viewQuiet_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.viewQuiet_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.viewQuiet_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.viewQuiet_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.viewQuiet_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.viewQuiet_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.viewQuiet_ok
  | sdiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Sdiv.viewQuiet_ok
  | udiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Udiv.viewQuiet_ok
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotVector.viewQuiet_ok
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotVector.viewQuiet_ok
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotElement.viewQuiet_ok
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotElement.viewQuiet_ok
  | setf_aarch64_instrs_integer_flags_setf, _, h
    => by cases h; exact Forms.FlagManipulate.Setf.viewQuiet_ok
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, _, h
    => by cases h; exact Forms.Crypto.SHA1C.viewQuiet_ok
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, _, h
    => by cases h; exact Forms.Crypto.SHA1H.viewQuiet_ok
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, _, h
    => by cases h; exact Forms.Crypto.SHA1M.viewQuiet_ok
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, _, h
    => by cases h; exact Forms.Crypto.SHA1P.viewQuiet_ok
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA1SU0.viewQuiet_ok
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA1SU1.viewQuiet_ok
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H.viewQuiet_ok
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H2.viewQuiet_ok
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA256SU0.viewQuiet_ok
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA256SU1.viewQuiet_ok
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, _, h
    => by cases h; exact Forms.Crypto.SHA512H.viewQuiet_ok
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, _, h
    => by cases h; exact Forms.Crypto.SHA512H2.viewQuiet_ok
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, _, h
    => by cases h; exact Forms.Crypto.SHA512SU0.viewQuiet_ok
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, _, h
    => by cases h; exact Forms.Crypto.SHA512SU1.viewQuiet_ok
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.ShaddVector.viewQuiet_ok
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.UhaddVector.viewQuiet_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlScalar.viewQuiet_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlVector.viewQuiet_ok
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift, _, h
    => by cases h; exact Forms.VectorArithmetic.Shll.viewQuiet_ok
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.ShsubVector.viewQuiet_ok
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.UhsubVector.viewQuiet_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliScalar.viewQuiet_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliVector.viewQuiet_ok
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW1.viewQuiet_ok
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW2.viewQuiet_ok
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, _, h
    => by cases h; exact Forms.Crypto.SM3SS1.viewQuiet_ok
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, _, h
    => by cases h; exact Forms.Crypto.SM3TT1A.viewQuiet_ok
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, _, h
    => by cases h; exact Forms.Crypto.SM3TT1B.viewQuiet_ok
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, _, h
    => by cases h; exact Forms.Crypto.SM3TT2A.viewQuiet_ok
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, _, h
    => by cases h; exact Forms.Crypto.SM3TT2B.viewQuiet_ok
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, _, h
    => by cases h; exact Forms.Crypto.SM4E.viewQuiet_ok
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, _, h
    => by cases h; exact Forms.Crypto.SM4EKEY.viewQuiet_ok
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Smaddl.viewQuiet_ok
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Smsubl.viewQuiet_ok
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Umaddl.viewQuiet_ok
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Umsubl.viewQuiet_ok
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg, _, h
    => by cases h; exact Forms.Cssc.Smax.viewQuiet_ok
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SmaxVector.viewQuiet_ok
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SminVector.viewQuiet_ok
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UmaxVector.viewQuiet_ok
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UminVector.viewQuiet_ok
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxp.viewQuiet_ok
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminp.viewQuiet_ok
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxp.viewQuiet_ok
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminp.viewQuiet_ok
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxv.viewQuiet_ok
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminv.viewQuiet_ok
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxv.viewQuiet_ok
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminv.viewQuiet_ok
  | smc_aarch64_instrs_system_exceptions_runtime_smc, _, h
    => by cases h; exact Forms.System.Smc.viewQuiet_ok
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg, _, h
    => by cases h; exact Forms.Cssc.Smin.viewQuiet_ok
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalVector.viewQuiet_ok
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslVector.viewQuiet_ok
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalVector.viewQuiet_ok
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslVector.viewQuiet_ok
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalElement.viewQuiet_ok
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslElement.viewQuiet_ok
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalElement.viewQuiet_ok
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslElement.viewQuiet_ok
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, _, h
    => by cases h; exact Forms.VectorTransfer.Smov.viewQuiet_ok
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Smulh.viewQuiet_ok
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Umulh.viewQuiet_ok
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullVector.viewQuiet_ok
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullVector.viewQuiet_ok
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullElement.viewQuiet_ok
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullElement.viewQuiet_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsScalar.viewQuiet_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsVector.viewQuiet_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegScalar.viewQuiet_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegVector.viewQuiet_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddScalar.viewQuiet_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddVector.viewQuiet_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddScalar.viewQuiet_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddVector.viewQuiet_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedScalar.viewQuiet_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedVector.viewQuiet_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedScalar.viewQuiet_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedVector.viewQuiet_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalScalar.viewQuiet_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalVector.viewQuiet_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslScalar.viewQuiet_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslVector.viewQuiet_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhScalar.viewQuiet_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhVector.viewQuiet_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhScalar.viewQuiet_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhVector.viewQuiet_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementScalar.viewQuiet_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementVector.viewQuiet_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementScalar.viewQuiet_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementVector.viewQuiet_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullScalar.viewQuiet_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullVector.viewQuiet_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedScalar.viewQuiet_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedVector.viewQuiet_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahScalar.viewQuiet_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahVector.viewQuiet_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshScalar.viewQuiet_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshVector.viewQuiet_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementScalar.viewQuiet_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementVector.viewQuiet_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementScalar.viewQuiet_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementVector.viewQuiet_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlScalar.viewQuiet_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlVector.viewQuiet_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlScalar.viewQuiet_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlVector.viewQuiet_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlScalar.viewQuiet_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlVector.viewQuiet_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlScalar.viewQuiet_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlVector.viewQuiet_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlScalar.viewQuiet_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlVector.viewQuiet_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlScalar.viewQuiet_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlVector.viewQuiet_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlScalar.viewQuiet_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlVector.viewQuiet_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshlScalar.viewQuiet_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushl.viewQuiet_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnScalar.viewQuiet_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnVector.viewQuiet_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnScalar.viewQuiet_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnVector.viewQuiet_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnScalar.viewQuiet_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnVector.viewQuiet_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnScalar.viewQuiet_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnVector.viewQuiet_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunScalar.viewQuiet_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunVector.viewQuiet_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunScalar.viewQuiet_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunVector.viewQuiet_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateScalar.viewQuiet_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateVector.viewQuiet_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateScalar.viewQuiet_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateVector.viewQuiet_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateScalar.viewQuiet_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateVector.viewQuiet_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubScalar.viewQuiet_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubVector.viewQuiet_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubScalar.viewQuiet_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubVector.viewQuiet_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnScalar.viewQuiet_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnVector.viewQuiet_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnScalar.viewQuiet_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnVector.viewQuiet_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunScalar.viewQuiet_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunVector.viewQuiet_ok
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.SrhaddVector.viewQuiet_ok
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.UrhaddVector.viewQuiet_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriScalar.viewQuiet_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriVector.viewQuiet_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrScalar.viewQuiet_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrVector.viewQuiet_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraScalar.viewQuiet_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraVector.viewQuiet_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrScalar.viewQuiet_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrVector.viewQuiet_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraScalar.viewQuiet_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraVector.viewQuiet_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrScalar.viewQuiet_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrVector.viewQuiet_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraScalar.viewQuiet_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraVector.viewQuiet_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrScalar.viewQuiet_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrVector.viewQuiet_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraScalar.viewQuiet_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraVector.viewQuiet_ok
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Sshll.viewQuiet_ok
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushll.viewQuiet_ok
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b, _, h
    => by cases h; exact Forms.LoadStore.St64b.viewQuiet_ok
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv, _, h
    => by cases h; exact Forms.LoadStore.St64bv.viewQuiet_ok
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0, _, h
    => by cases h; exact Forms.LoadStore.St64bv0.viewQuiet_ok
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress, _, h
    => by cases h; exact Forms.SubtractPointer.Subp.viewQuiet_ok
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, _, h
    => by cases h; exact Forms.SubtractPointer.Subps.viewQuiet_ok
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SudotElement.viewQuiet_ok
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotElement.viewQuiet_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddScalar.viewQuiet_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddVector.viewQuiet_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddScalar.viewQuiet_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddVector.viewQuiet_ok
  | svc_aarch64_instrs_system_exceptions_runtime_svc, _, h
    => by cases h; exact Forms.System.Svc.viewQuiet_ok
  | swp_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWP.viewQuiet_ok
  | swpb_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPB.viewQuiet_ok
  | swph_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPH.viewQuiet_ok
  | swpp_aarch64_instrs_memory_atomicops_swp_128, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPP.viewQuiet_ok
  | sys_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysl_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysp_aarch64_instrs_system_sysops_128, _, h => nomatch h
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbl.viewQuiet_ok
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbx.viewQuiet_ok
  | tbnz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBNZ.viewQuiet_ok
  | tbz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBZ.viewQuiet_ok
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn1.viewQuiet_ok
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn2.viewQuiet_ok
  | udf_perm_undef_aarch64_instrs_udf, _, h => by cases h; exact Forms.System.Udf.viewQuiet_ok
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg, _, h
    => by cases h; exact Forms.Cssc.Umax.viewQuiet_ok
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg, _, h
    => by cases h; exact Forms.Cssc.Umin.viewQuiet_ok
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, _, h
    => by cases h; exact Forms.VectorTransfer.Umov.viewQuiet_ok
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Urecpe.viewQuiet_ok
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Ursqrte.viewQuiet_ok
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp1.viewQuiet_ok
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp2.viewQuiet_ok
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, h => nomatch h
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, h => nomatch h
  | xaflag_aarch64_instrs_integer_flags_xaflag, _, h
    => by cases h; exact Forms.FlagManipulate.Xaflag.viewQuiet_ok
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, _, h
    => by cases h; exact Forms.Crypto.XAR.viewQuiet_ok
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Xpac.viewQuiet_ok
  | xpac_aarch64_instrs_integer_pac_strip_hint, _, h
    => by cases h; exact Forms.System.XpacHint.viewQuiet_ok
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat, _, h
    => by cases h; exact Forms.VectorArithmetic.Xtn.viewQuiet_ok
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip1.viewQuiet_ok
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip2.viewQuiet_ok
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Smmla.viewQuiet_ok
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Ummla.viewQuiet_ok
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Usmmla.viewQuiet_ok
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotVector.viewQuiet_ok
  | CNTD_R_S__, _, h => by cases h; exact Forms.Sve.Cntd.viewQuiet_ok
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fadd.viewQuiet_ok
  | fdiv_float_aarch64_instrs_float_arithmetic_div, _, h
    => by cases h; exact Forms.ScalarFP.Fdiv.viewQuiet_ok
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fmadd.viewQuiet_ok
  | fmax_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmax.viewQuiet_ok
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmaxnm.viewQuiet_ok
  | fmin_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmin.viewQuiet_ok
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fminnm.viewQuiet_ok
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fmsub.viewQuiet_ok
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.Fmul.viewQuiet_ok
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmadd.viewQuiet_ok
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmsub.viewQuiet_ok
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmul.viewQuiet_ok
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary, _, h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fsub.viewQuiet_ok

end IsaWitness.Forms
end
