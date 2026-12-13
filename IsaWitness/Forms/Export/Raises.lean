module
public import IsaWitness.Forms.Export.Data
public import IsaWitness.Forms.AddSubCarry.Raises0
public import IsaWitness.Forms.AddSubExtend.Raises0
public import IsaWitness.Forms.AddSubImm.Raises0
public import IsaWitness.Forms.AddSubShift.Raises0
public import IsaWitness.Forms.AddressRelative.Raises0
public import IsaWitness.Forms.Bitfield.Raises0
public import IsaWitness.Forms.Branch.Raises0_0
public import IsaWitness.Forms.Branch.Raises0_1
public import IsaWitness.Forms.Conditional.Raises0
public import IsaWitness.Forms.Crc.Raises0
public import IsaWitness.Forms.Crypto.Raises0_0
public import IsaWitness.Forms.Crypto.Raises0_1
public import IsaWitness.Forms.Crypto.Raises0_2
public import IsaWitness.Forms.Cssc.Raises0
public import IsaWitness.Forms.Divide.Raises0
public import IsaWitness.Forms.Extract.Raises0
public import IsaWitness.Forms.FlagManipulate.Raises0
public import IsaWitness.Forms.IntegerPac.Raises0
public import IsaWitness.Forms.LeadingCount.Raises0
public import IsaWitness.Forms.LoadStore.Raises0_0
public import IsaWitness.Forms.LoadStore.Raises0_1
public import IsaWitness.Forms.LoadStore.Raises0_2
public import IsaWitness.Forms.LoadStore.Raises0_3
public import IsaWitness.Forms.LoadStore.Raises0_4
public import IsaWitness.Forms.LoadStore.Raises0_5
public import IsaWitness.Forms.LoadStore.Raises0_6
public import IsaWitness.Forms.LoadStore.Raises0_7
public import IsaWitness.Forms.LoadStore.Raises1_0
public import IsaWitness.Forms.LoadStore.Raises1_1
public import IsaWitness.Forms.LoadStore.Raises1_2
public import IsaWitness.Forms.LoadStore.Raises1_3
public import IsaWitness.Forms.LoadStore.Raises1_4
public import IsaWitness.Forms.LogicalImm.Raises0
public import IsaWitness.Forms.LogicalShift.Raises0
public import IsaWitness.Forms.MoveWide.Raises0
public import IsaWitness.Forms.Multiply.Raises0
public import IsaWitness.Forms.MultiplySubLong.Raises0
public import IsaWitness.Forms.Reversal.Raises0
public import IsaWitness.Forms.ScalarFP.Raises0_0
public import IsaWitness.Forms.ScalarFP.Raises0_1
public import IsaWitness.Forms.ScalarFP.Raises0_2
public import IsaWitness.Forms.ScalarFP.Raises0_3
public import IsaWitness.Forms.ScalarFP.Raises0_4
public import IsaWitness.Forms.ScalarFP.Raises0_5
public import IsaWitness.Forms.ScalarFP.Raises0_6
public import IsaWitness.Forms.ScalarFP.Raises0_7
public import IsaWitness.Forms.ScalarFP.Raises1_0
public import IsaWitness.Forms.ScalarFP.Raises1_1
public import IsaWitness.Forms.ScalarFP.Raises1_2
public import IsaWitness.Forms.ScalarFP.Raises1_3
public import IsaWitness.Forms.SimdFpImmediate.Raises0
public import IsaWitness.Forms.SimdFpLiteral.Raises0
public import IsaWitness.Forms.SimdFpOrdered.Raises0
public import IsaWitness.Forms.SimdFpPair.Raises0
public import IsaWitness.Forms.SimdFpRegister.Raises0
public import IsaWitness.Forms.SimdFpUnsigned.Raises0
public import IsaWitness.Forms.SimdStructure.Raises0_0
public import IsaWitness.Forms.SimdStructure.Raises0_1
public import IsaWitness.Forms.SimdStructure.Raises0_2
public import IsaWitness.Forms.SimdStructure.Raises0_3
public import IsaWitness.Forms.SubtractPointer.Raises0
public import IsaWitness.Forms.Sve.Raises0
public import IsaWitness.Forms.System.Raises0_0
public import IsaWitness.Forms.System.Raises0_1
public import IsaWitness.Forms.System.Raises0_2
public import IsaWitness.Forms.VariableShift.Raises0
public import IsaWitness.Forms.VectorArithmetic.Raises0_0
public import IsaWitness.Forms.VectorArithmetic.Raises0_1
public import IsaWitness.Forms.VectorArithmetic.Raises0_2
public import IsaWitness.Forms.VectorArithmetic.Raises0_3
public import IsaWitness.Forms.VectorArithmetic.Raises0_4
public import IsaWitness.Forms.VectorArithmetic.Raises0_5
public import IsaWitness.Forms.VectorArithmetic.Raises0_6
public import IsaWitness.Forms.VectorArithmetic.Raises0_7
public import IsaWitness.Forms.VectorArithmetic.Raises1_0
public import IsaWitness.Forms.VectorArithmetic.Raises1_1
public import IsaWitness.Forms.VectorArithmetic.Raises1_2
public import IsaWitness.Forms.VectorArithmetic.Raises1_3
public import IsaWitness.Forms.VectorArithmetic.Raises1_4
public import IsaWitness.Forms.VectorArithmetic.Raises1_5
public import IsaWitness.Forms.VectorArithmetic.Raises1_6
public import IsaWitness.Forms.VectorArithmetic.Raises1_7
public import IsaWitness.Forms.VectorArithmetic.Raises2_0
public import IsaWitness.Forms.VectorArithmetic.Raises2_1
public import IsaWitness.Forms.VectorArithmetic.Raises2_2
public import IsaWitness.Forms.VectorArithmetic.Raises2_3
public import IsaWitness.Forms.VectorLogical.Raises0_0
public import IsaWitness.Forms.VectorLogical.Raises0_1
public import IsaWitness.Forms.VectorPermute.Raises0
public import IsaWitness.Forms.VectorTransfer.Raises0

/-! Dispatch of the proved per-form raise facts over `Export.data` (gen_export.py, D852). -/

public section
set_option autoImplicit false
namespace IsaWitness.Forms
open IsaWitness.Std IsaWitness.Forms.Impl

open Form in
theorem Export.raiseKinds_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.AllProgs (·.Raises d.raiseKinds)
  | abs_aarch64_instrs_integer_arithmetic_unary_abs, _, h
    => by cases h; exact Forms.Cssc.Abs.raiseKinds_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsScalar.raiseKinds_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsVector.raiseKinds_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegScalar.raiseKinds_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegVector.raiseKinds_ok
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adc.raiseKinds_ok
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adcs.raiseKinds_ok
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbc.raiseKinds_ok
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbcs.raiseKinds_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddScalar.raiseKinds_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddVector.raiseKinds_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubScalar.raiseKinds_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubVector.raiseKinds_ok
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Add.raiseKinds_ok
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Adds.raiseKinds_ok
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Sub.raiseKinds_ok
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Subs.raiseKinds_ok
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Add.raiseKinds_ok
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Adds.raiseKinds_ok
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Sub.raiseKinds_ok
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Subs.raiseKinds_ok
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Add.raiseKinds_ok
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Adds.raiseKinds_ok
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Sub.raiseKinds_ok
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Subs.raiseKinds_ok
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Addhn.raiseKinds_ok
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Raddhn.raiseKinds_ok
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Rsubhn.raiseKinds_ok
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Subhn.raiseKinds_ok
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpVector.raiseKinds_ok
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpScalar.raiseKinds_ok
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Addv.raiseKinds_ok
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adr.raiseKinds_ok
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adrp.raiseKinds_ok
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESD.raiseKinds_ok
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESE.raiseKinds_ok
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESIMC.raiseKinds_ok
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESMC.raiseKinds_ok
  | and_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.And.raiseKinds_ok
  | ands_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Ands.raiseKinds_ok
  | eor_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Eor.raiseKinds_ok
  | orr_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Orr.raiseKinds_ok
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.And.raiseKinds_ok
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.BicReg.raiseKinds_ok
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.Orn.raiseKinds_ok
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.OrrReg.raiseKinds_ok
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.And.raiseKinds_ok
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Ands.raiseKinds_ok
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bic.raiseKinds_ok
  | bics_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bics.raiseKinds_ok
  | eon_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eon.raiseKinds_ok
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eor.raiseKinds_ok
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orn.raiseKinds_ok
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orr.raiseKinds_ok
  | asrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Asrv.raiseKinds_ok
  | lslv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lslv.raiseKinds_ok
  | lsrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lsrv.raiseKinds_ok
  | rorv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Rorv.raiseKinds_ok
  | autda_aarch64_instrs_integer_pac_autda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autda.raiseKinds_ok
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autdb.raiseKinds_ok
  | autia_aarch64_instrs_integer_pac_autia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autia.raiseKinds_ok
  | autia_aarch64_instrs_integer_pac_autia_hint, _, h
    => by cases h; exact Forms.System.Autia.raiseKinds_ok
  | autib_aarch64_instrs_integer_pac_autib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autib.raiseKinds_ok
  | autib_aarch64_instrs_integer_pac_autib_hint, _, h
    => by cases h; exact Forms.System.Autib.raiseKinds_ok
  | axflag_aarch64_instrs_integer_flags_axflag, _, h
    => by cases h; exact Forms.FlagManipulate.Axflag.raiseKinds_ok
  | b_uncond_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.B.raiseKinds_ok
  | bl_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.BL.raiseKinds_ok
  | b_cond_aarch64_instrs_branch_conditional_cond, _, h
    => by cases h; exact Forms.Branch.BCond.raiseKinds_ok
  | bc_cond_aarch64_instrs_branch_conditional_hinted, _, h
    => by cases h; exact Forms.Branch.BCCond.raiseKinds_ok
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, _, h
    => by cases h; exact Forms.Crypto.BCAX.raiseKinds_ok
  | bfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Bfm.raiseKinds_ok
  | sbfm_aarch64_instrs_integer_bitfield, _, h
    => by cases h; exact Forms.Bitfield.Sbfm.raiseKinds_ok
  | ubfm_aarch64_instrs_integer_bitfield, _, h
    => by cases h; exact Forms.Bitfield.Ubfm.raiseKinds_ok
  | bic_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.BicImm.raiseKinds_ok
  | movi_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Movi.raiseKinds_ok
  | mvni_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Mvni.raiseKinds_ok
  | orr_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.OrrImm.raiseKinds_ok
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bif.raiseKinds_ok
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bit.raiseKinds_ok
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bsl.raiseKinds_ok
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Eor.raiseKinds_ok
  | blr_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLR.raiseKinds_ok
  | blra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLRA.raiseKinds_ok
  | br_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BR.raiseKinds_ok
  | bra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BRA.raiseKinds_ok
  | ret_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RET.raiseKinds_ok
  | reta_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RETA.raiseKinds_ok
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint, _, h
    => by cases h; exact Forms.System.Brk.raiseKinds_ok
  | bti_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.BTI.raiseKinds_ok
  | chkfeat_aarch64_instrs_system_hints, _, h
    => by cases h; exact Forms.System.Chkfeat.raiseKinds_ok
  | clrbhb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Clrbhb.raiseKinds_ok
  | csdb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Csdb.raiseKinds_ok
  | dgh_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Dgh.raiseKinds_ok
  | esb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Esb.raiseKinds_ok
  | gcsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.GCSB.raiseKinds_ok
  | hint_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Hint.raiseKinds_ok
  | nop_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Nop.raiseKinds_ok
  | psb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Psb.raiseKinds_ok
  | sev_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sev.raiseKinds_ok
  | sevl_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sevl.raiseKinds_ok
  | tsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Tsb.raiseKinds_ok
  | wfe_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfe.raiseKinds_ok
  | wfi_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfi.raiseKinds_ok
  | yield_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Yield.raiseKinds_ok
  | cas_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CAS.raiseKinds_ok
  | casb_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASB.raiseKinds_ok
  | cash_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASH.raiseKinds_ok
  | cbnz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBNZ.raiseKinds_ok
  | cbz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBZ.raiseKinds_ok
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmnReg.raiseKinds_ok
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmpReg.raiseKinds_ok
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmnImm.raiseKinds_ok
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmpImm.raiseKinds_ok
  | cfinv_aarch64_instrs_integer_flags_cfinv, _, h
    => by cases h; exact Forms.FlagManipulate.Cfinv.raiseKinds_ok
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Cls.raiseKinds_ok
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Clz.raiseKinds_ok
  | cls_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Cls.raiseKinds_ok
  | clz_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Clz.raiseKinds_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZeroScalar.raiseKinds_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZero.raiseKinds_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZeroScalar.raiseKinds_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZero.raiseKinds_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZeroScalar.raiseKinds_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZero.raiseKinds_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZeroScalar.raiseKinds_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZero.raiseKinds_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqRegScalar.raiseKinds_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqReg.raiseKinds_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmtstScalar.raiseKinds_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmtst.raiseKinds_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeRegScalar.raiseKinds_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeReg.raiseKinds_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtRegScalar.raiseKinds_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtReg.raiseKinds_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhiScalar.raiseKinds_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhi.raiseKinds_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhsScalar.raiseKinds_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhs.raiseKinds_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZeroScalar.raiseKinds_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZero.raiseKinds_ok
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.Cssc.Cnt.raiseKinds_ok
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.VectorArithmetic.Cnt.raiseKinds_ok
  | crc32_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32.raiseKinds_ok
  | crc32c_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32c.raiseKinds_ok
  | csel_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csel.raiseKinds_ok
  | csinc_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinc.raiseKinds_ok
  | csinv_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinv.raiseKinds_ok
  | csneg_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csneg.raiseKinds_ok
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz, _, h
    => by cases h; exact Forms.Cssc.Ctz.raiseKinds_ok
  | dcps1_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps2_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps3_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dmb_aarch64_instrs_system_barriers_dmb, _, h => by cases h; exact Forms.System.Dmb.raiseKinds_ok
  | drps_aarch64_instrs_branch_unconditional_dret, _, h
    => by cases h; exact Forms.Branch.DRPS.raiseKinds_ok
  | dsb_aarch64_instrs_system_barriers_dsb, _, h => by cases h; exact Forms.System.Dsb.raiseKinds_ok
  | dsb_aarch64_instrs_system_barriers_dsb_nxs, _, h
    => by cases h; exact Forms.System.DsbNxs.raiseKinds_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, _, h
    => by cases h; exact Forms.VectorTransfer.DupScalar.raiseKinds_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, _, h
    => by cases h; exact Forms.VectorTransfer.DupVector.raiseKinds_ok
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, _, h
    => by cases h; exact Forms.VectorTransfer.DupGeneral.raiseKinds_ok
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, _, h
    => by cases h; exact Forms.Crypto.EOR3.raiseKinds_ok
  | eret_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERET.raiseKinds_ok
  | ereta_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERETA.raiseKinds_ok
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, _, h
    => by cases h; exact Forms.VectorPermute.Ext.raiseKinds_ok
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate, _, h
    => by cases h; exact Forms.Extract.Extr.raiseKinds_ok
  | fabs_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fabs.raiseKinds_ok
  | fmov_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fmov.raiseKinds_ok
  | fneg_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fneg.raiseKinds_ok
  | fccmp_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmp.raiseKinds_ok
  | fccmpe_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmpe.raiseKinds_ok
  | fcmp_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmp.raiseKinds_ok
  | fcmpe_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmpe.raiseKinds_ok
  | fcsel_float_aarch64_instrs_float_move_fp_select, _, h
    => by cases h; exact Forms.ScalarFP.Fcsel.raiseKinds_ok
  | fcvt_float_aarch64_instrs_float_convert_fp, _, h
    => by cases h; exact Forms.ScalarFP.Fcvt.raiseKinds_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfScalar.raiseKinds_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullScalar.raiseKinds_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfVector.raiseKinds_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullVector.raiseKinds_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfScalar.raiseKinds_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullScalar.raiseKinds_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfVector.raiseKinds_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullVector.raiseKinds_ok
  | fcvtas_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtas.raiseKinds_ok
  | fcvtau_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtau.raiseKinds_ok
  | fcvtms_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtms.raiseKinds_ok
  | fcvtmu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtmu.raiseKinds_ok
  | fcvtns_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtns.raiseKinds_ok
  | fcvtnu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtnu.raiseKinds_ok
  | fcvtps_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtps.raiseKinds_ok
  | fcvtpu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtpu.raiseKinds_ok
  | fcvtzs_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzs.raiseKinds_ok
  | fcvtzu_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzu.raiseKinds_ok
  | fjcvtzs_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fjcvtzs.raiseKinds_ok
  | fmov_float_gen_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.FmovGen.raiseKinds_ok
  | scvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Scvtf.raiseKinds_ok
  | ucvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Ucvtf.raiseKinds_ok
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtl.raiseKinds_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfScalar.raiseKinds_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullScalar.raiseKinds_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfVector.raiseKinds_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullVector.raiseKinds_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfScalar.raiseKinds_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullScalar.raiseKinds_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfVector.raiseKinds_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullVector.raiseKinds_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfScalar.raiseKinds_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullScalar.raiseKinds_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfVector.raiseKinds_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullVector.raiseKinds_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfScalar.raiseKinds_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullScalar.raiseKinds_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfVector.raiseKinds_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullVector.raiseKinds_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfScalar.raiseKinds_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullScalar.raiseKinds_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfVector.raiseKinds_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullVector.raiseKinds_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfScalar.raiseKinds_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullScalar.raiseKinds_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfVector.raiseKinds_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullVector.raiseKinds_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfScalar.raiseKinds_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullScalar.raiseKinds_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfVector.raiseKinds_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullVector.raiseKinds_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfScalar.raiseKinds_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullScalar.raiseKinds_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfVector.raiseKinds_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullVector.raiseKinds_ok
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtn.raiseKinds_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnScalar.raiseKinds_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnVector.raiseKinds_ok
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzs.raiseKinds_ok
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzu.raiseKinds_ok
  | scvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Scvtf.raiseKinds_ok
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Ucvtf.raiseKinds_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.raiseKinds_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.raiseKinds_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.raiseKinds_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.raiseKinds_ok
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi, _, h
    => by cases h; exact Forms.VectorLogical.FmovHalfImmediate.raiseKinds_ok
  | fmov_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.FmovImmediate.raiseKinds_ok
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm, _, h
    => by cases h; exact Forms.ScalarFP.FmovImm.raiseKinds_ok
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32x.raiseKinds_ok
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32z.raiseKinds_ok
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64x.raiseKinds_ok
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64z.raiseKinds_ok
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.raiseKinds_ok
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.raiseKinds_ok
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.raiseKinds_ok
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.raiseKinds_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.raiseKinds_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAVector.raiseKinds_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.raiseKinds_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIVector.raiseKinds_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.raiseKinds_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMVector.raiseKinds_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.raiseKinds_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNVector.raiseKinds_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.raiseKinds_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPVector.raiseKinds_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.raiseKinds_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXVector.raiseKinds_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.raiseKinds_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZVector.raiseKinds_ok
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintA.raiseKinds_ok
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintI.raiseKinds_ok
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintM.raiseKinds_ok
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintN.raiseKinds_ok
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintP.raiseKinds_ok
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintX.raiseKinds_ok
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintZ.raiseKinds_ok
  | hlt_aarch64_instrs_system_exceptions_debug_halt, _, h
    => by cases h; exact Forms.System.Hlt.raiseKinds_ok
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc, _, h
    => by cases h; exact Forms.System.Hvc.raiseKinds_ok
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsVector.raiseKinds_ok
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsGeneral.raiseKinds_ok
  | isb_aarch64_instrs_system_barriers_isb, _, h => by cases h; exact Forms.System.Isb.raiseKinds_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Lane.raiseKinds_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1LanePost.raiseKinds_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Replicate.raiseKinds_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1ReplicatePost.raiseKinds_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Lane.raiseKinds_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2LanePost.raiseKinds_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Replicate.raiseKinds_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2ReplicatePost.raiseKinds_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Lane.raiseKinds_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3LanePost.raiseKinds_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Replicate.raiseKinds_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3ReplicatePost.raiseKinds_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Lane.raiseKinds_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4LanePost.raiseKinds_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Replicate.raiseKinds_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4ReplicatePost.raiseKinds_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1Lane.raiseKinds_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1LanePost.raiseKinds_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2Lane.raiseKinds_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2LanePost.raiseKinds_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3Lane.raiseKinds_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3LanePost.raiseKinds_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4Lane.raiseKinds_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4LanePost.raiseKinds_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1.raiseKinds_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1MultiplePost.raiseKinds_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2.raiseKinds_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2MultiplePost.raiseKinds_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3.raiseKinds_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3MultiplePost.raiseKinds_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4.raiseKinds_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4MultiplePost.raiseKinds_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1.raiseKinds_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1MultiplePost.raiseKinds_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2.raiseKinds_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2MultiplePost.raiseKinds_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3.raiseKinds_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3MultiplePost.raiseKinds_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4.raiseKinds_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4MultiplePost.raiseKinds_ok
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc, _, h
    => by cases h; exact Forms.LoadStore.Ld64b.raiseKinds_ok
  | ldadd_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADD.raiseKinds_ok
  | ldaddb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDB.raiseKinds_ok
  | ldaddh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDH.raiseKinds_ok
  | ldclr_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLR.raiseKinds_ok
  | ldclrb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRB.raiseKinds_ok
  | ldclrh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRH.raiseKinds_ok
  | ldeor_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEOR.raiseKinds_ok
  | ldeorb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORB.raiseKinds_ok
  | ldeorh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORH.raiseKinds_ok
  | ldset_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSET.raiseKinds_ok
  | ldsetb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETB.raiseKinds_ok
  | ldseth_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETH.raiseKinds_ok
  | ldsmax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAX.raiseKinds_ok
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXB.raiseKinds_ok
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXH.raiseKinds_ok
  | ldsmin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMIN.raiseKinds_ok
  | ldsminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINB.raiseKinds_ok
  | ldsminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINH.raiseKinds_ok
  | ldumax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAX.raiseKinds_ok
  | ldumaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXB.raiseKinds_ok
  | ldumaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXH.raiseKinds_ok
  | ldumin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMIN.raiseKinds_ok
  | lduminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINB.raiseKinds_ok
  | lduminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINH.raiseKinds_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR.raiseKinds_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR_WB.raiseKinds_ok
  | ldaprb_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRB.raiseKinds_ok
  | ldaprh_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRH.raiseKinds_ok
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPUR.raiseKinds_ok
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURB.raiseKinds_ok
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURH.raiseKinds_ok
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSB.raiseKinds_ok
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSH.raiseKinds_ok
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSW.raiseKinds_ok
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLUR.raiseKinds_ok
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURB.raiseKinds_ok
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURH.raiseKinds_ok
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Ldapur.raiseKinds_ok
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Stlur.raiseKinds_ok
  | ldar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAR.raiseKinds_ok
  | ldarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARB.raiseKinds_ok
  | ldarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARH.raiseKinds_ok
  | ldlar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLAR.raiseKinds_ok
  | ldlarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARB.raiseKinds_ok
  | ldlarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARH.raiseKinds_ok
  | stllr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLR.raiseKinds_ok
  | stllrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRB.raiseKinds_ok
  | stllrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRH.raiseKinds_ok
  | stlr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR.raiseKinds_ok
  | stlr_aarch64_instrs_memory_ordered_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR_WB.raiseKinds_ok
  | stlrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRB.raiseKinds_ok
  | stlrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRH.raiseKinds_ok
  | ldaxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXP.raiseKinds_ok
  | ldxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXP.raiseKinds_ok
  | stlxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXP.raiseKinds_ok
  | stxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXP.raiseKinds_ok
  | ldaxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXR.raiseKinds_ok
  | ldaxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRB.raiseKinds_ok
  | ldaxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRH.raiseKinds_ok
  | ldxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXR.raiseKinds_ok
  | ldxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRB.raiseKinds_ok
  | ldxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRH.raiseKinds_ok
  | stlxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXR.raiseKinds_ok
  | stlxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRB.raiseKinds_ok
  | stlxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRH.raiseKinds_ok
  | stxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXR.raiseKinds_ok
  | stxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRB.raiseKinds_ok
  | stxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRH.raiseKinds_ok
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRP.raiseKinds_ok
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Ldnp.raiseKinds_ok
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Stnp.raiseKinds_ok
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Ldnp.raiseKinds_ok
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Stnp.raiseKinds_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPost.raiseKinds_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPre.raiseKinds_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.LdpOffset.raiseKinds_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPost.raiseKinds_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPre.raiseKinds_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.StpOffset.raiseKinds_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPost.raiseKinds_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPre.raiseKinds_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpOffset.raiseKinds_ok
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPost.raiseKinds_ok
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPre.raiseKinds_ok
  | ldpsw_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpswOffset.raiseKinds_ok
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPost.raiseKinds_ok
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPre.raiseKinds_ok
  | stp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.StpOffset.raiseKinds_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPost.raiseKinds_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPre.raiseKinds_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Ldr.raiseKinds_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPost.raiseKinds_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPre.raiseKinds_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Str.raiseKinds_ok
  | ldr_lit_gen_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrLit.raiseKinds_ok
  | ldrsw_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrswLit.raiseKinds_ok
  | prfm_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.PrfmLit.raiseKinds_ok
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, _, h
    => by cases h; exact Forms.SimdFpLiteral.raiseKinds_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPost.raiseKinds_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPre.raiseKinds_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrImmU.raiseKinds_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPost.raiseKinds_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPre.raiseKinds_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmU.raiseKinds_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPost.raiseKinds_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPre.raiseKinds_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmU.raiseKinds_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPost.raiseKinds_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPre.raiseKinds_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmU.raiseKinds_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPost.raiseKinds_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPre.raiseKinds_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmU.raiseKinds_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPost.raiseKinds_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPre.raiseKinds_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmU.raiseKinds_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPost.raiseKinds_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPre.raiseKinds_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrImmU.raiseKinds_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPost.raiseKinds_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPre.raiseKinds_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrbImmU.raiseKinds_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPost.raiseKinds_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPre.raiseKinds_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrhImmU.raiseKinds_ok
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrReg.raiseKinds_ok
  | ldrb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrbReg.raiseKinds_ok
  | ldrh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrhReg.raiseKinds_ok
  | ldrsb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrsbReg.raiseKinds_ok
  | ldrsh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrshReg.raiseKinds_ok
  | ldrsw_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrswReg.raiseKinds_ok
  | prfm_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.PrfmReg.raiseKinds_ok
  | str_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrReg.raiseKinds_ok
  | strb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrbReg.raiseKinds_ok
  | strh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrhReg.raiseKinds_ok
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Ldr.raiseKinds_ok
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Str.raiseKinds_ok
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac, _, h
    => by cases h; exact Forms.LoadStore.Ldra.raiseKinds_ok
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETP.raiseKinds_ok
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtr.raiseKinds_ok
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrb.raiseKinds_ok
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrh.raiseKinds_ok
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsb.raiseKinds_ok
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsh.raiseKinds_ok
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsw.raiseKinds_ok
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttr.raiseKinds_ok
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrb.raiseKinds_ok
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrh.raiseKinds_ok
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Ldur.raiseKinds_ok
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Stur.raiseKinds_ok
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldur.raiseKinds_ok
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurb.raiseKinds_ok
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurh.raiseKinds_ok
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursb.raiseKinds_ok
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursh.raiseKinds_ok
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursw.raiseKinds_ok
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Prfum.raiseKinds_ok
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Stur.raiseKinds_ok
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturb.raiseKinds_ok
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturh.raiseKinds_ok
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Madd.raiseKinds_ok
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Msub.raiseKinds_ok
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaVector.raiseKinds_ok
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsVector.raiseKinds_ok
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaElement.raiseKinds_ok
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsElement.raiseKinds_ok
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movk.raiseKinds_ok
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movn.raiseKinds_ok
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movz.raiseKinds_ok
  | mrs_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_reg_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_imm_aarch64_instrs_system_register_cpsr, _, h => nomatch h
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.MulVector.raiseKinds_ok
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.PmulVector.raiseKinds_ok
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MulElement.raiseKinds_ok
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, _, h
    => by cases h; exact Forms.VectorLogical.Not.raiseKinds_ok
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacda.raiseKinds_ok
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacdb.raiseKinds_ok
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src, _, h
    => by cases h; exact Forms.IntegerPac.Pacga.raiseKinds_ok
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacia.raiseKinds_ok
  | pacia_aarch64_instrs_integer_pac_pacia_hint, _, h
    => by cases h; exact Forms.System.PaciaHint.raiseKinds_ok
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacib.raiseKinds_ok
  | pacib_aarch64_instrs_integer_pac_pacib_hint, _, h
    => by cases h; exact Forms.System.PacibHint.raiseKinds_ok
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly, _, h
    => by cases h; exact Forms.Crypto.PMULL.raiseKinds_ok
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.PrfmImm.raiseKinds_ok
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, _, h
    => by cases h; exact Forms.Crypto.RAX1.raiseKinds_ok
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit, _, h
    => by cases h; exact Forms.VectorArithmetic.Rbit.raiseKinds_ok
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit, _, h
    => by cases h; exact Forms.Reversal.Rbit.raiseKinds_ok
  | rev_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev.raiseKinds_ok
  | rev16_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev16.raiseKinds_ok
  | rev32_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev32.raiseKinds_ok
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev16.raiseKinds_ok
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev32.raiseKinds_ok
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev64.raiseKinds_ok
  | rmif_aarch64_instrs_integer_flags_rmif, _, h
    => by cases h; exact Forms.FlagManipulate.Rmif.raiseKinds_ok
  | rprfm_reg_aarch64_instrs_memory_single_general_range, _, h
    => by cases h; exact Forms.LoadStore.Rprfm.raiseKinds_ok
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Rshrn.raiseKinds_ok
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Shrn.raiseKinds_ok
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabaVector.raiseKinds_ok
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdVector.raiseKinds_ok
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabaVector.raiseKinds_ok
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdVector.raiseKinds_ok
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabalVector.raiseKinds_ok
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdlVector.raiseKinds_ok
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabalVector.raiseKinds_ok
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdlVector.raiseKinds_ok
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Sadalp.raiseKinds_ok
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlp.raiseKinds_ok
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uadalp.raiseKinds_ok
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlp.raiseKinds_ok
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddl.raiseKinds_ok
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubl.raiseKinds_ok
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddl.raiseKinds_ok
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubl.raiseKinds_ok
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlv.raiseKinds_ok
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlv.raiseKinds_ok
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddw.raiseKinds_ok
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubw.raiseKinds_ok
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddw.raiseKinds_ok
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubw.raiseKinds_ok
  | sb_aarch64_instrs_system_barriers_sb, _, h => by cases h; exact Forms.System.Sb.raiseKinds_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.raiseKinds_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.raiseKinds_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.raiseKinds_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.raiseKinds_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.raiseKinds_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.raiseKinds_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.raiseKinds_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.raiseKinds_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.raiseKinds_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.raiseKinds_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.raiseKinds_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.raiseKinds_ok
  | sdiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Sdiv.raiseKinds_ok
  | udiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Udiv.raiseKinds_ok
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotVector.raiseKinds_ok
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotVector.raiseKinds_ok
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotElement.raiseKinds_ok
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotElement.raiseKinds_ok
  | setf_aarch64_instrs_integer_flags_setf, _, h
    => by cases h; exact Forms.FlagManipulate.Setf.raiseKinds_ok
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, _, h
    => by cases h; exact Forms.Crypto.SHA1C.raiseKinds_ok
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, _, h
    => by cases h; exact Forms.Crypto.SHA1H.raiseKinds_ok
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, _, h
    => by cases h; exact Forms.Crypto.SHA1M.raiseKinds_ok
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, _, h
    => by cases h; exact Forms.Crypto.SHA1P.raiseKinds_ok
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA1SU0.raiseKinds_ok
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA1SU1.raiseKinds_ok
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H.raiseKinds_ok
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H2.raiseKinds_ok
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA256SU0.raiseKinds_ok
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA256SU1.raiseKinds_ok
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, _, h
    => by cases h; exact Forms.Crypto.SHA512H.raiseKinds_ok
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, _, h
    => by cases h; exact Forms.Crypto.SHA512H2.raiseKinds_ok
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, _, h
    => by cases h; exact Forms.Crypto.SHA512SU0.raiseKinds_ok
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, _, h
    => by cases h; exact Forms.Crypto.SHA512SU1.raiseKinds_ok
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.ShaddVector.raiseKinds_ok
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.UhaddVector.raiseKinds_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlScalar.raiseKinds_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlVector.raiseKinds_ok
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift, _, h
    => by cases h; exact Forms.VectorArithmetic.Shll.raiseKinds_ok
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.ShsubVector.raiseKinds_ok
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.UhsubVector.raiseKinds_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliScalar.raiseKinds_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliVector.raiseKinds_ok
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW1.raiseKinds_ok
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW2.raiseKinds_ok
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, _, h
    => by cases h; exact Forms.Crypto.SM3SS1.raiseKinds_ok
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, _, h
    => by cases h; exact Forms.Crypto.SM3TT1A.raiseKinds_ok
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, _, h
    => by cases h; exact Forms.Crypto.SM3TT1B.raiseKinds_ok
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, _, h
    => by cases h; exact Forms.Crypto.SM3TT2A.raiseKinds_ok
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, _, h
    => by cases h; exact Forms.Crypto.SM3TT2B.raiseKinds_ok
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, _, h
    => by cases h; exact Forms.Crypto.SM4E.raiseKinds_ok
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, _, h
    => by cases h; exact Forms.Crypto.SM4EKEY.raiseKinds_ok
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Smaddl.raiseKinds_ok
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Smsubl.raiseKinds_ok
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Umaddl.raiseKinds_ok
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Umsubl.raiseKinds_ok
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg, _, h
    => by cases h; exact Forms.Cssc.Smax.raiseKinds_ok
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SmaxVector.raiseKinds_ok
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SminVector.raiseKinds_ok
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UmaxVector.raiseKinds_ok
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UminVector.raiseKinds_ok
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxp.raiseKinds_ok
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminp.raiseKinds_ok
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxp.raiseKinds_ok
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminp.raiseKinds_ok
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxv.raiseKinds_ok
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminv.raiseKinds_ok
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxv.raiseKinds_ok
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminv.raiseKinds_ok
  | smc_aarch64_instrs_system_exceptions_runtime_smc, _, h
    => by cases h; exact Forms.System.Smc.raiseKinds_ok
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg, _, h
    => by cases h; exact Forms.Cssc.Smin.raiseKinds_ok
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalVector.raiseKinds_ok
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslVector.raiseKinds_ok
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalVector.raiseKinds_ok
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslVector.raiseKinds_ok
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalElement.raiseKinds_ok
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslElement.raiseKinds_ok
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalElement.raiseKinds_ok
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslElement.raiseKinds_ok
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, _, h
    => by cases h; exact Forms.VectorTransfer.Smov.raiseKinds_ok
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Smulh.raiseKinds_ok
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Umulh.raiseKinds_ok
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullVector.raiseKinds_ok
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullVector.raiseKinds_ok
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullElement.raiseKinds_ok
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullElement.raiseKinds_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsScalar.raiseKinds_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsVector.raiseKinds_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegScalar.raiseKinds_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegVector.raiseKinds_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddScalar.raiseKinds_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddVector.raiseKinds_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddScalar.raiseKinds_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddVector.raiseKinds_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedScalar.raiseKinds_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedVector.raiseKinds_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedScalar.raiseKinds_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedVector.raiseKinds_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalScalar.raiseKinds_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalVector.raiseKinds_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslScalar.raiseKinds_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslVector.raiseKinds_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhScalar.raiseKinds_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhVector.raiseKinds_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhScalar.raiseKinds_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhVector.raiseKinds_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementScalar.raiseKinds_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementVector.raiseKinds_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementScalar.raiseKinds_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementVector.raiseKinds_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullScalar.raiseKinds_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullVector.raiseKinds_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedScalar.raiseKinds_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedVector.raiseKinds_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahScalar.raiseKinds_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahVector.raiseKinds_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshScalar.raiseKinds_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshVector.raiseKinds_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementScalar.raiseKinds_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementVector.raiseKinds_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementScalar.raiseKinds_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementVector.raiseKinds_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlScalar.raiseKinds_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlVector.raiseKinds_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlScalar.raiseKinds_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlVector.raiseKinds_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlScalar.raiseKinds_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlVector.raiseKinds_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlScalar.raiseKinds_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlVector.raiseKinds_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlScalar.raiseKinds_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlVector.raiseKinds_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlScalar.raiseKinds_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlVector.raiseKinds_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlScalar.raiseKinds_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlVector.raiseKinds_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshlScalar.raiseKinds_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushl.raiseKinds_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnScalar.raiseKinds_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnVector.raiseKinds_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnScalar.raiseKinds_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnVector.raiseKinds_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnScalar.raiseKinds_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnVector.raiseKinds_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnScalar.raiseKinds_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnVector.raiseKinds_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunScalar.raiseKinds_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunVector.raiseKinds_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunScalar.raiseKinds_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunVector.raiseKinds_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateScalar.raiseKinds_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateVector.raiseKinds_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateScalar.raiseKinds_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateVector.raiseKinds_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateScalar.raiseKinds_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateVector.raiseKinds_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubScalar.raiseKinds_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubVector.raiseKinds_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubScalar.raiseKinds_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubVector.raiseKinds_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnScalar.raiseKinds_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnVector.raiseKinds_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnScalar.raiseKinds_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnVector.raiseKinds_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunScalar.raiseKinds_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunVector.raiseKinds_ok
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.SrhaddVector.raiseKinds_ok
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.UrhaddVector.raiseKinds_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriScalar.raiseKinds_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriVector.raiseKinds_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrScalar.raiseKinds_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrVector.raiseKinds_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraScalar.raiseKinds_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraVector.raiseKinds_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrScalar.raiseKinds_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrVector.raiseKinds_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraScalar.raiseKinds_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraVector.raiseKinds_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrScalar.raiseKinds_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrVector.raiseKinds_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraScalar.raiseKinds_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraVector.raiseKinds_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrScalar.raiseKinds_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrVector.raiseKinds_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraScalar.raiseKinds_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraVector.raiseKinds_ok
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Sshll.raiseKinds_ok
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushll.raiseKinds_ok
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b, _, h
    => by cases h; exact Forms.LoadStore.St64b.raiseKinds_ok
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv, _, h
    => by cases h; exact Forms.LoadStore.St64bv.raiseKinds_ok
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0, _, h
    => by cases h; exact Forms.LoadStore.St64bv0.raiseKinds_ok
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress, _, h
    => by cases h; exact Forms.SubtractPointer.Subp.raiseKinds_ok
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, _, h
    => by cases h; exact Forms.SubtractPointer.Subps.raiseKinds_ok
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SudotElement.raiseKinds_ok
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotElement.raiseKinds_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddScalar.raiseKinds_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddVector.raiseKinds_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddScalar.raiseKinds_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddVector.raiseKinds_ok
  | svc_aarch64_instrs_system_exceptions_runtime_svc, _, h
    => by cases h; exact Forms.System.Svc.raiseKinds_ok
  | swp_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWP.raiseKinds_ok
  | swpb_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPB.raiseKinds_ok
  | swph_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPH.raiseKinds_ok
  | swpp_aarch64_instrs_memory_atomicops_swp_128, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPP.raiseKinds_ok
  | sys_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysl_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysp_aarch64_instrs_system_sysops_128, _, h => nomatch h
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbl.raiseKinds_ok
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbx.raiseKinds_ok
  | tbnz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBNZ.raiseKinds_ok
  | tbz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBZ.raiseKinds_ok
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn1.raiseKinds_ok
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn2.raiseKinds_ok
  | udf_perm_undef_aarch64_instrs_udf, _, h => by cases h; exact Forms.System.Udf.raiseKinds_ok
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg, _, h
    => by cases h; exact Forms.Cssc.Umax.raiseKinds_ok
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg, _, h
    => by cases h; exact Forms.Cssc.Umin.raiseKinds_ok
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, _, h
    => by cases h; exact Forms.VectorTransfer.Umov.raiseKinds_ok
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Urecpe.raiseKinds_ok
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Ursqrte.raiseKinds_ok
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp1.raiseKinds_ok
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp2.raiseKinds_ok
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, h => nomatch h
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, h => nomatch h
  | xaflag_aarch64_instrs_integer_flags_xaflag, _, h
    => by cases h; exact Forms.FlagManipulate.Xaflag.raiseKinds_ok
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, _, h
    => by cases h; exact Forms.Crypto.XAR.raiseKinds_ok
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Xpac.raiseKinds_ok
  | xpac_aarch64_instrs_integer_pac_strip_hint, _, h
    => by cases h; exact Forms.System.XpacHint.raiseKinds_ok
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat, _, h
    => by cases h; exact Forms.VectorArithmetic.Xtn.raiseKinds_ok
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip1.raiseKinds_ok
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip2.raiseKinds_ok
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Smmla.raiseKinds_ok
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Ummla.raiseKinds_ok
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Usmmla.raiseKinds_ok
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotVector.raiseKinds_ok
  | CNTD_R_S__, _, h => by cases h; exact Forms.Sve.Cntd.raiseKinds_ok
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fadd.raiseKinds_ok
  | fdiv_float_aarch64_instrs_float_arithmetic_div, _, h
    => by cases h; exact Forms.ScalarFP.Fdiv.raiseKinds_ok
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fmadd.raiseKinds_ok
  | fmax_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmax.raiseKinds_ok
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmaxnm.raiseKinds_ok
  | fmin_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmin.raiseKinds_ok
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fminnm.raiseKinds_ok
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fmsub.raiseKinds_ok
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.Fmul.raiseKinds_ok
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmadd.raiseKinds_ok
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmsub.raiseKinds_ok
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmul.raiseKinds_ok
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary, _, h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fsub.raiseKinds_ok

open Form in
theorem Export.raises_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.raises = false → d.AllProgs (·.NoRaise)
  | abs_aarch64_instrs_integer_arithmetic_unary_abs, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adc.raises_ok
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adcs.raises_ok
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbc.raises_ok
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbcs.raises_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Add.raises_ok
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Adds.raises_ok
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Sub.raises_ok
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Subs.raises_ok
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adr.raises_ok
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adrp.raises_ok
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | and_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ands_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | eor_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | orr_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | bics_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | eon_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | asrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Asrv.raises_ok
  | lslv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lslv.raises_ok
  | lsrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lsrv.raises_ok
  | rorv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Rorv.raises_ok
  | autda_aarch64_instrs_integer_pac_autda_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | autia_aarch64_instrs_integer_pac_autia_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | autia_aarch64_instrs_integer_pac_autia_hint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | autib_aarch64_instrs_integer_pac_autib_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | autib_aarch64_instrs_integer_pac_autib_hint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | axflag_aarch64_instrs_integer_flags_axflag, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | b_uncond_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.B.raises_ok
  | bl_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.BL.raises_ok
  | b_cond_aarch64_instrs_branch_conditional_cond, _, h
    => by cases h; exact Forms.Branch.BCond.raises_ok
  | bc_cond_aarch64_instrs_branch_conditional_hinted, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | bfm_aarch64_instrs_integer_bitfield, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | sbfm_aarch64_instrs_integer_bitfield, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | ubfm_aarch64_instrs_integer_bitfield, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | bic_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | movi_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | mvni_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | orr_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | blr_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLR.raises_ok
  | blra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | br_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BR.raises_ok
  | bra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ret_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RET.raises_ok
  | reta_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint, _, h
    => by cases h; exact Forms.System.Brk.raises_ok
  | bti_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.BTI.raises_ok
  | chkfeat_aarch64_instrs_system_hints, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | clrbhb_aarch64_instrs_system_hints, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | csdb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Csdb.raises_ok
  | dgh_aarch64_instrs_system_hints, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | esb_aarch64_instrs_system_hints, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | gcsb_aarch64_instrs_system_hints, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | hint_aarch64_instrs_system_hints, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | nop_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Nop.raises_ok
  | psb_aarch64_instrs_system_hints, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | sev_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sev.raises_ok
  | sevl_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sevl.raises_ok
  | tsb_aarch64_instrs_system_hints, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | wfe_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfe.raises_ok
  | wfi_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfi.raises_ok
  | yield_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Yield.raises_ok
  | cas_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | casb_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cash_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cbnz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBNZ.raises_ok
  | cbz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBZ.raises_ok
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmnReg.raises_ok
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmpReg.raises_ok
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmnImm.raises_ok
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmpImm.raises_ok
  | cfinv_aarch64_instrs_integer_flags_cfinv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cls_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Cls.raises_ok
  | clz_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Clz.raises_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | crc32_aarch64_instrs_integer_crc, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | crc32c_aarch64_instrs_integer_crc, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | csel_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csel.raises_ok
  | csinc_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinc.raises_ok
  | csinv_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinv.raises_ok
  | csneg_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csneg.raises_ok
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | dcps1_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps2_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps3_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dmb_aarch64_instrs_system_barriers_dmb, _, h => by cases h; exact Forms.System.Dmb.raises_ok
  | drps_aarch64_instrs_branch_unconditional_dret, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | dsb_aarch64_instrs_system_barriers_dsb, _, h => by cases h; exact Forms.System.Dsb.raises_ok
  | dsb_aarch64_instrs_system_barriers_dsb_nxs, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | eret_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ereta_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fabs_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmov_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fneg_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fccmp_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fccmpe_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcmp_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcmpe_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcsel_float_aarch64_instrs_float_move_fp_select, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvt_float_aarch64_instrs_float_convert_fp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtas_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtau_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtms_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtmu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtns_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtnu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtps_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtpu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzs_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzu_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fjcvtzs_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmov_float_gen_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | scvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ucvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | scvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmov_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | hlt_aarch64_instrs_system_exceptions_debug_halt, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | isb_aarch64_instrs_system_barriers_isb, _, h => by cases h; exact Forms.System.Isb.raises_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldadd_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldaddb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldaddh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldclr_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldclrb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldclrh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldeor_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldeorb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldeorh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldset_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldsetb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldseth_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldsmax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldsmin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldsminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldsminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldumax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldumaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldumaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldumin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | lduminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | lduminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldapr_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR.raises_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldaprb_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRB.raises_ok
  | ldaprh_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRH.raises_ok
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPUR.raises_ok
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURB.raises_ok
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURH.raises_ok
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSB.raises_ok
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSH.raises_ok
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSW.raises_ok
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLUR.raises_ok
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURB.raises_ok
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURH.raises_ok
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAR.raises_ok
  | ldarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARB.raises_ok
  | ldarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARH.raises_ok
  | ldlar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLAR.raises_ok
  | ldlarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARB.raises_ok
  | ldlarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARH.raises_ok
  | stllr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLR.raises_ok
  | stllrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRB.raises_ok
  | stllrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRH.raises_ok
  | stlr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR.raises_ok
  | stlr_aarch64_instrs_memory_ordered_writeback, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stlrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRB.raises_ok
  | stlrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRH.raises_ok
  | ldaxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stlxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldaxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXR.raises_ok
  | ldaxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRB.raises_ok
  | ldaxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRH.raises_ok
  | ldxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXR.raises_ok
  | ldxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRB.raises_ok
  | ldxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRH.raises_ok
  | stlxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stlxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stlxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldpsw_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldr_lit_gen_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrLit.raises_ok
  | ldrsw_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrswLit.raises_ok
  | prfm_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.PrfmLit.raises_ok
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrImmU.raises_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmU.raises_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmU.raises_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmU.raises_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmU.raises_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmU.raises_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrImmU.raises_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrbImmU.raises_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrhImmU.raises_ok
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldrsw_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | prfm_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.PrfmReg.raises_ok
  | str_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | strb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | strh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Prfum.raises_ok
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Madd.raises_ok
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Msub.raises_ok
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | mrs_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_reg_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_imm_aarch64_instrs_system_register_cpsr, _, h => nomatch h
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pacia_aarch64_instrs_integer_pac_pacia_hint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pacib_aarch64_instrs_integer_pac_pacib_hint, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.PrfmImm.raises_ok
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit, _, h
    => by cases h; exact Forms.Reversal.Rbit.raises_ok
  | rev_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rev16_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rev32_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev32.raises_ok
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rmif_aarch64_instrs_integer_flags_rmif, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | rprfm_reg_aarch64_instrs_memory_single_general_range, _, h
    => by cases h; exact Forms.LoadStore.Rprfm.raises_ok
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sb_aarch64_instrs_system_barriers_sb, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sdiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Sdiv.raises_ok
  | udiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Udiv.raises_ok
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | setf_aarch64_instrs_integer_flags_setf, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Smaddl.raises_ok
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Smsubl.raises_ok
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Umaddl.raises_ok
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Umsubl.raises_ok
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smc_aarch64_instrs_system_exceptions_runtime_smc, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Smulh.raises_ok
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Umulh.raises_ok
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | svc_aarch64_instrs_system_exceptions_runtime_svc, _, h
    => by cases h; exact Forms.System.Svc.raises_ok
  | swp_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | swpb_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | swph_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | swpp_aarch64_instrs_memory_atomicops_swp_128, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | sys_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysl_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysp_aarch64_instrs_system_sysops_128, _, h => nomatch h
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | tbnz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBNZ.raises_ok
  | tbz_aarch64_instrs_branch_conditional_test, _, h => by cases h; exact Forms.Branch.TBZ.raises_ok
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | udf_perm_undef_aarch64_instrs_udf, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, h => nomatch h
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, h => nomatch h
  | xaflag_aarch64_instrs_integer_flags_xaflag, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | xpac_aarch64_instrs_integer_pac_strip_hint, _, h
    => by cases h; exact Forms.System.XpacHint.raises_ok
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | CNTD_R_S__, _, h => by cases h; intro hr; exact absurd hr (by decide)
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fdiv_float_aarch64_instrs_float_arithmetic_div, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmax_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmin_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; intro hr; exact absurd hr (by decide)
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary, _, h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; intro hr; exact absurd hr (by decide)

end IsaWitness.Forms
end
