module
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Forms.AddSubCarry.Frames0
public import IsaWitness.Forms.AddSubExtend.Frames0
public import IsaWitness.Forms.AddSubImm.Frames0
public import IsaWitness.Forms.AddSubShift.Frames0
public import IsaWitness.Forms.AddressRelative.Frames0
public import IsaWitness.Forms.Bitfield.Frames0
public import IsaWitness.Forms.Branch.Frames0_0
public import IsaWitness.Forms.Branch.Frames0_1
public import IsaWitness.Forms.Conditional.Frames0
public import IsaWitness.Forms.Crc.Frames0
public import IsaWitness.Forms.Crypto.Frames0_0
public import IsaWitness.Forms.Crypto.Frames0_1
public import IsaWitness.Forms.Crypto.Frames0_2
public import IsaWitness.Forms.Cssc.Frames0
public import IsaWitness.Forms.Divide.Frames0
public import IsaWitness.Forms.Extract.Frames0
public import IsaWitness.Forms.FlagManipulate.Frames0
public import IsaWitness.Forms.IntegerPac.Frames0
public import IsaWitness.Forms.LeadingCount.Frames0
public import IsaWitness.Forms.LoadStore.Frames0_0
public import IsaWitness.Forms.LoadStore.Frames0_1
public import IsaWitness.Forms.LoadStore.Frames0_2
public import IsaWitness.Forms.LoadStore.Frames0_3
public import IsaWitness.Forms.LoadStore.Frames0_4
public import IsaWitness.Forms.LoadStore.Frames0_5
public import IsaWitness.Forms.LoadStore.Frames0_6
public import IsaWitness.Forms.LoadStore.Frames0_7
public import IsaWitness.Forms.LoadStore.Frames1_0
public import IsaWitness.Forms.LoadStore.Frames1_1
public import IsaWitness.Forms.LoadStore.Frames1_2
public import IsaWitness.Forms.LoadStore.Frames1_3
public import IsaWitness.Forms.LoadStore.Frames1_4
public import IsaWitness.Forms.LogicalImm.Frames0
public import IsaWitness.Forms.LogicalShift.Frames0
public import IsaWitness.Forms.MoveWide.Frames0
public import IsaWitness.Forms.Multiply.Frames0
public import IsaWitness.Forms.MultiplySubLong.Frames0
public import IsaWitness.Forms.Reversal.Frames0
public import IsaWitness.Forms.ScalarFP.Frames0_0
public import IsaWitness.Forms.ScalarFP.Frames0_1
public import IsaWitness.Forms.ScalarFP.Frames0_2
public import IsaWitness.Forms.ScalarFP.Frames0_3
public import IsaWitness.Forms.ScalarFP.Frames0_4
public import IsaWitness.Forms.ScalarFP.Frames0_5
public import IsaWitness.Forms.ScalarFP.Frames0_6
public import IsaWitness.Forms.ScalarFP.Frames0_7
public import IsaWitness.Forms.ScalarFP.Frames1_0
public import IsaWitness.Forms.ScalarFP.Frames1_1
public import IsaWitness.Forms.ScalarFP.Frames1_2
public import IsaWitness.Forms.ScalarFP.Frames1_3
public import IsaWitness.Forms.SimdFpImmediate.Frames0
public import IsaWitness.Forms.SimdFpLiteral.Frames0
public import IsaWitness.Forms.SimdFpOrdered.Frames0
public import IsaWitness.Forms.SimdFpPair.Frames0
public import IsaWitness.Forms.SimdFpRegister.Frames0
public import IsaWitness.Forms.SimdFpUnsigned.Frames0
public import IsaWitness.Forms.SimdStructure.Frames0_0
public import IsaWitness.Forms.SimdStructure.Frames0_1
public import IsaWitness.Forms.SimdStructure.Frames0_2
public import IsaWitness.Forms.SimdStructure.Frames0_3
public import IsaWitness.Forms.SubtractPointer.Frames0
public import IsaWitness.Forms.Sve.Frames0
public import IsaWitness.Forms.System.Frames0_0
public import IsaWitness.Forms.System.Frames0_1
public import IsaWitness.Forms.System.Frames0_2
public import IsaWitness.Forms.VariableShift.Frames0
public import IsaWitness.Forms.VectorArithmetic.Frames0_0
public import IsaWitness.Forms.VectorArithmetic.Frames0_1
public import IsaWitness.Forms.VectorArithmetic.Frames0_2
public import IsaWitness.Forms.VectorArithmetic.Frames0_3
public import IsaWitness.Forms.VectorArithmetic.Frames0_4
public import IsaWitness.Forms.VectorArithmetic.Frames0_5
public import IsaWitness.Forms.VectorArithmetic.Frames0_6
public import IsaWitness.Forms.VectorArithmetic.Frames0_7
public import IsaWitness.Forms.VectorArithmetic.Frames1_0
public import IsaWitness.Forms.VectorArithmetic.Frames1_1
public import IsaWitness.Forms.VectorArithmetic.Frames1_2
public import IsaWitness.Forms.VectorArithmetic.Frames1_3
public import IsaWitness.Forms.VectorArithmetic.Frames1_4
public import IsaWitness.Forms.VectorArithmetic.Frames1_5
public import IsaWitness.Forms.VectorArithmetic.Frames1_6
public import IsaWitness.Forms.VectorArithmetic.Frames1_7
public import IsaWitness.Forms.VectorArithmetic.Frames2_0
public import IsaWitness.Forms.VectorArithmetic.Frames2_1
public import IsaWitness.Forms.VectorArithmetic.Frames2_2
public import IsaWitness.Forms.VectorArithmetic.Frames2_3
public import IsaWitness.Forms.VectorLogical.Frames0_0
public import IsaWitness.Forms.VectorLogical.Frames0_1
public import IsaWitness.Forms.VectorPermute.Frames0
public import IsaWitness.Forms.VectorTransfer.Frames0

/-! Dispatch of the per-form frame-preservation facts over `Export.data` (gen_export.py, D852). -/

public section
set_option autoImplicit false
namespace IsaWitness.Forms
open IsaWitness.Std IsaWitness.Forms.Impl

open Form in
theorem Export.framesOk : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.AllProgs (·.FramesOK)
  | abs_aarch64_instrs_integer_arithmetic_unary_abs, _, h
    => by cases h; exact Forms.Cssc.Abs.framesOk
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsScalar.framesOk
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsVector.framesOk
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegScalar.framesOk
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegVector.framesOk
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adc.framesOk
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adcs.framesOk
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbc.framesOk
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbcs.framesOk
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddScalar.framesOk
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddVector.framesOk
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubScalar.framesOk
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubVector.framesOk
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Add.framesOk
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Adds.framesOk
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Sub.framesOk
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Subs.framesOk
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Add.framesOk
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Adds.framesOk
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Sub.framesOk
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Subs.framesOk
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Add.framesOk
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Adds.framesOk
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Sub.framesOk
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Subs.framesOk
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Addhn.framesOk
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Raddhn.framesOk
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Rsubhn.framesOk
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Subhn.framesOk
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpVector.framesOk
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpScalar.framesOk
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Addv.framesOk
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adr.framesOk
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adrp.framesOk
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESD.framesOk
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESE.framesOk
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESIMC.framesOk
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESMC.framesOk
  | and_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.And.framesOk
  | ands_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Ands.framesOk
  | eor_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Eor.framesOk
  | orr_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Orr.framesOk
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.And.framesOk
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.BicReg.framesOk
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.Orn.framesOk
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.OrrReg.framesOk
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.And.framesOk
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Ands.framesOk
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bic.framesOk
  | bics_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bics.framesOk
  | eon_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eon.framesOk
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eor.framesOk
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orn.framesOk
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orr.framesOk
  | asrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Asrv.framesOk
  | lslv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lslv.framesOk
  | lsrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lsrv.framesOk
  | rorv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Rorv.framesOk
  | autda_aarch64_instrs_integer_pac_autda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autda.framesOk
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autdb.framesOk
  | autia_aarch64_instrs_integer_pac_autia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autia.framesOk
  | autia_aarch64_instrs_integer_pac_autia_hint, _, h
    => by cases h; exact Forms.System.Autia.framesOk
  | autib_aarch64_instrs_integer_pac_autib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autib.framesOk
  | autib_aarch64_instrs_integer_pac_autib_hint, _, h
    => by cases h; exact Forms.System.Autib.framesOk
  | axflag_aarch64_instrs_integer_flags_axflag, _, h
    => by cases h; exact Forms.FlagManipulate.Axflag.framesOk
  | b_uncond_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.B.framesOk
  | bl_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.BL.framesOk
  | b_cond_aarch64_instrs_branch_conditional_cond, _, h
    => by cases h; exact Forms.Branch.BCond.framesOk
  | bc_cond_aarch64_instrs_branch_conditional_hinted, _, h
    => by cases h; exact Forms.Branch.BCCond.framesOk
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, _, h
    => by cases h; exact Forms.Crypto.BCAX.framesOk
  | bfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Bfm.framesOk
  | sbfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Sbfm.framesOk
  | ubfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Ubfm.framesOk
  | bic_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.BicImm.framesOk
  | movi_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Movi.framesOk
  | mvni_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Mvni.framesOk
  | orr_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.OrrImm.framesOk
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bif.framesOk
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bit.framesOk
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bsl.framesOk
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Eor.framesOk
  | blr_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLR.framesOk
  | blra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLRA.framesOk
  | br_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BR.framesOk
  | bra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BRA.framesOk
  | ret_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RET.framesOk
  | reta_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RETA.framesOk
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint, _, h
    => by cases h; exact Forms.System.Brk.framesOk
  | bti_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.BTI.framesOk
  | chkfeat_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Chkfeat.framesOk
  | clrbhb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Clrbhb.framesOk
  | csdb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Csdb.framesOk
  | dgh_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Dgh.framesOk
  | esb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Esb.framesOk
  | gcsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.GCSB.framesOk
  | hint_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Hint.framesOk
  | nop_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Nop.framesOk
  | psb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Psb.framesOk
  | sev_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sev.framesOk
  | sevl_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sevl.framesOk
  | tsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Tsb.framesOk
  | wfe_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfe.framesOk
  | wfi_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfi.framesOk
  | yield_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Yield.framesOk
  | cas_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CAS.framesOk
  | casb_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASB.framesOk
  | cash_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASH.framesOk
  | cbnz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBNZ.framesOk
  | cbz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBZ.framesOk
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmnReg.framesOk
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmpReg.framesOk
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmnImm.framesOk
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmpImm.framesOk
  | cfinv_aarch64_instrs_integer_flags_cfinv, _, h
    => by cases h; exact Forms.FlagManipulate.Cfinv.framesOk
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Cls.framesOk
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Clz.framesOk
  | cls_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Cls.framesOk
  | clz_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Clz.framesOk
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZeroScalar.framesOk
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZero.framesOk
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZeroScalar.framesOk
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZero.framesOk
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZeroScalar.framesOk
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZero.framesOk
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZeroScalar.framesOk
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZero.framesOk
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqRegScalar.framesOk
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqReg.framesOk
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmtstScalar.framesOk
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmtst.framesOk
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeRegScalar.framesOk
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeReg.framesOk
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtRegScalar.framesOk
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtReg.framesOk
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhiScalar.framesOk
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhi.framesOk
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhsScalar.framesOk
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhs.framesOk
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZeroScalar.framesOk
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZero.framesOk
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.Cssc.Cnt.framesOk
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.VectorArithmetic.Cnt.framesOk
  | crc32_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32.framesOk
  | crc32c_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32c.framesOk
  | csel_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csel.framesOk
  | csinc_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinc.framesOk
  | csinv_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinv.framesOk
  | csneg_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csneg.framesOk
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz, _, h
    => by cases h; exact Forms.Cssc.Ctz.framesOk
  | dcps1_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps2_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps3_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dmb_aarch64_instrs_system_barriers_dmb, _, h => by cases h; exact Forms.System.Dmb.framesOk
  | drps_aarch64_instrs_branch_unconditional_dret, _, h
    => by cases h; exact Forms.Branch.DRPS.framesOk
  | dsb_aarch64_instrs_system_barriers_dsb, _, h => by cases h; exact Forms.System.Dsb.framesOk
  | dsb_aarch64_instrs_system_barriers_dsb_nxs, _, h
    => by cases h; exact Forms.System.DsbNxs.framesOk
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, _, h
    => by cases h; exact Forms.VectorTransfer.DupScalar.framesOk
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, _, h
    => by cases h; exact Forms.VectorTransfer.DupVector.framesOk
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, _, h
    => by cases h; exact Forms.VectorTransfer.DupGeneral.framesOk
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, _, h
    => by cases h; exact Forms.Crypto.EOR3.framesOk
  | eret_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERET.framesOk
  | ereta_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERETA.framesOk
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, _, h
    => by cases h; exact Forms.VectorPermute.Ext.framesOk
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate, _, h
    => by cases h; exact Forms.Extract.Extr.framesOk
  | fabs_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fabs.framesOk
  | fmov_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fmov.framesOk
  | fneg_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fneg.framesOk
  | fccmp_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmp.framesOk
  | fccmpe_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmpe.framesOk
  | fcmp_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmp.framesOk
  | fcmpe_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmpe.framesOk
  | fcsel_float_aarch64_instrs_float_move_fp_select, _, h
    => by cases h; exact Forms.ScalarFP.Fcsel.framesOk
  | fcvt_float_aarch64_instrs_float_convert_fp, _, h
    => by cases h; exact Forms.ScalarFP.Fcvt.framesOk
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfScalar.framesOk
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullScalar.framesOk
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfVector.framesOk
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullVector.framesOk
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfScalar.framesOk
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullScalar.framesOk
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfVector.framesOk
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullVector.framesOk
  | fcvtas_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtas.framesOk
  | fcvtau_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtau.framesOk
  | fcvtms_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtms.framesOk
  | fcvtmu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtmu.framesOk
  | fcvtns_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtns.framesOk
  | fcvtnu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtnu.framesOk
  | fcvtps_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtps.framesOk
  | fcvtpu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtpu.framesOk
  | fcvtzs_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzs.framesOk
  | fcvtzu_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzu.framesOk
  | fjcvtzs_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fjcvtzs.framesOk
  | fmov_float_gen_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.FmovGen.framesOk
  | scvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Scvtf.framesOk
  | ucvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Ucvtf.framesOk
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtl.framesOk
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfScalar.framesOk
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullScalar.framesOk
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfVector.framesOk
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullVector.framesOk
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfScalar.framesOk
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullScalar.framesOk
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfVector.framesOk
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullVector.framesOk
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfScalar.framesOk
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullScalar.framesOk
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfVector.framesOk
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullVector.framesOk
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfScalar.framesOk
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullScalar.framesOk
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfVector.framesOk
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullVector.framesOk
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfScalar.framesOk
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullScalar.framesOk
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfVector.framesOk
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullVector.framesOk
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfScalar.framesOk
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullScalar.framesOk
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfVector.framesOk
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullVector.framesOk
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfScalar.framesOk
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullScalar.framesOk
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfVector.framesOk
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullVector.framesOk
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfScalar.framesOk
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullScalar.framesOk
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfVector.framesOk
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullVector.framesOk
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtn.framesOk
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnScalar.framesOk
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnVector.framesOk
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzs.framesOk
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzu.framesOk
  | scvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Scvtf.framesOk
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Ucvtf.framesOk
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.framesOk
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.framesOk
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.framesOk
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.framesOk
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi, _, h
    => by cases h; exact Forms.VectorLogical.FmovHalfImmediate.framesOk
  | fmov_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.FmovImmediate.framesOk
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm, _, h
    => by cases h; exact Forms.ScalarFP.FmovImm.framesOk
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32x.framesOk
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32z.framesOk
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64x.framesOk
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64z.framesOk
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.framesOk
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.framesOk
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.framesOk
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.framesOk
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.framesOk
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAVector.framesOk
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.framesOk
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIVector.framesOk
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.framesOk
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMVector.framesOk
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.framesOk
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNVector.framesOk
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.framesOk
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPVector.framesOk
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.framesOk
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXVector.framesOk
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.framesOk
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZVector.framesOk
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintA.framesOk
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintI.framesOk
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintM.framesOk
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintN.framesOk
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintP.framesOk
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintX.framesOk
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintZ.framesOk
  | hlt_aarch64_instrs_system_exceptions_debug_halt, _, h
    => by cases h; exact Forms.System.Hlt.framesOk
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc, _, h
    => by cases h; exact Forms.System.Hvc.framesOk
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsVector.framesOk
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsGeneral.framesOk
  | isb_aarch64_instrs_system_barriers_isb, _, h => by cases h; exact Forms.System.Isb.framesOk
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Lane.framesOk
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1LanePost.framesOk
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Replicate.framesOk
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1ReplicatePost.framesOk
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Lane.framesOk
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2LanePost.framesOk
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Replicate.framesOk
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2ReplicatePost.framesOk
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Lane.framesOk
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3LanePost.framesOk
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Replicate.framesOk
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3ReplicatePost.framesOk
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Lane.framesOk
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4LanePost.framesOk
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Replicate.framesOk
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4ReplicatePost.framesOk
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1Lane.framesOk
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1LanePost.framesOk
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2Lane.framesOk
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2LanePost.framesOk
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3Lane.framesOk
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3LanePost.framesOk
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4Lane.framesOk
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4LanePost.framesOk
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1.framesOk
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1MultiplePost.framesOk
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2.framesOk
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2MultiplePost.framesOk
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3.framesOk
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3MultiplePost.framesOk
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4.framesOk
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4MultiplePost.framesOk
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1.framesOk
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1MultiplePost.framesOk
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2.framesOk
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2MultiplePost.framesOk
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3.framesOk
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3MultiplePost.framesOk
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4.framesOk
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4MultiplePost.framesOk
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc, _, h
    => by cases h; exact Forms.LoadStore.Ld64b.framesOk
  | ldadd_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADD.framesOk
  | ldaddb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDB.framesOk
  | ldaddh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDH.framesOk
  | ldclr_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLR.framesOk
  | ldclrb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRB.framesOk
  | ldclrh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRH.framesOk
  | ldeor_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEOR.framesOk
  | ldeorb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORB.framesOk
  | ldeorh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORH.framesOk
  | ldset_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSET.framesOk
  | ldsetb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETB.framesOk
  | ldseth_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETH.framesOk
  | ldsmax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAX.framesOk
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXB.framesOk
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXH.framesOk
  | ldsmin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMIN.framesOk
  | ldsminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINB.framesOk
  | ldsminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINH.framesOk
  | ldumax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAX.framesOk
  | ldumaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXB.framesOk
  | ldumaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXH.framesOk
  | ldumin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMIN.framesOk
  | lduminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINB.framesOk
  | lduminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINH.framesOk
  | ldapr_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR.framesOk
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR_WB.framesOk
  | ldaprb_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRB.framesOk
  | ldaprh_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRH.framesOk
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPUR.framesOk
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURB.framesOk
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURH.framesOk
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSB.framesOk
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSH.framesOk
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSW.framesOk
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLUR.framesOk
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURB.framesOk
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURH.framesOk
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Ldapur.framesOk
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Stlur.framesOk
  | ldar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAR.framesOk
  | ldarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARB.framesOk
  | ldarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARH.framesOk
  | ldlar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLAR.framesOk
  | ldlarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARB.framesOk
  | ldlarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARH.framesOk
  | stllr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLR.framesOk
  | stllrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRB.framesOk
  | stllrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRH.framesOk
  | stlr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR.framesOk
  | stlr_aarch64_instrs_memory_ordered_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR_WB.framesOk
  | stlrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRB.framesOk
  | stlrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRH.framesOk
  | ldaxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXP.framesOk
  | ldxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXP.framesOk
  | stlxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXP.framesOk
  | stxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXP.framesOk
  | ldaxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXR.framesOk
  | ldaxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRB.framesOk
  | ldaxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRH.framesOk
  | ldxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXR.framesOk
  | ldxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRB.framesOk
  | ldxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRH.framesOk
  | stlxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXR.framesOk
  | stlxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRB.framesOk
  | stlxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRH.framesOk
  | stxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXR.framesOk
  | stxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRB.framesOk
  | stxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRH.framesOk
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRP.framesOk
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Ldnp.framesOk
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Stnp.framesOk
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Ldnp.framesOk
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Stnp.framesOk
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPost.framesOk
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPre.framesOk
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.LdpOffset.framesOk
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPost.framesOk
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPre.framesOk
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.StpOffset.framesOk
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPost.framesOk
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPre.framesOk
  | ldp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpOffset.framesOk
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPost.framesOk
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPre.framesOk
  | ldpsw_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpswOffset.framesOk
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPost.framesOk
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPre.framesOk
  | stp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.StpOffset.framesOk
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPost.framesOk
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPre.framesOk
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Ldr.framesOk
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPost.framesOk
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPre.framesOk
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Str.framesOk
  | ldr_lit_gen_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrLit.framesOk
  | ldrsw_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrswLit.framesOk
  | prfm_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.PrfmLit.framesOk
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, _, h
    => by cases h; exact Forms.SimdFpLiteral.framesOk
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPost.framesOk
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPre.framesOk
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrImmU.framesOk
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPost.framesOk
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPre.framesOk
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmU.framesOk
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPost.framesOk
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPre.framesOk
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmU.framesOk
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPost.framesOk
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPre.framesOk
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmU.framesOk
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPost.framesOk
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPre.framesOk
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmU.framesOk
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPost.framesOk
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPre.framesOk
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmU.framesOk
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPost.framesOk
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPre.framesOk
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrImmU.framesOk
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPost.framesOk
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPre.framesOk
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrbImmU.framesOk
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPost.framesOk
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPre.framesOk
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrhImmU.framesOk
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrReg.framesOk
  | ldrb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrbReg.framesOk
  | ldrh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrhReg.framesOk
  | ldrsb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrsbReg.framesOk
  | ldrsh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrshReg.framesOk
  | ldrsw_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrswReg.framesOk
  | prfm_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.PrfmReg.framesOk
  | str_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrReg.framesOk
  | strb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrbReg.framesOk
  | strh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrhReg.framesOk
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Ldr.framesOk
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Str.framesOk
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac, _, h
    => by cases h; exact Forms.LoadStore.Ldra.framesOk
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETP.framesOk
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtr.framesOk
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrb.framesOk
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrh.framesOk
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsb.framesOk
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsh.framesOk
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsw.framesOk
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttr.framesOk
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrb.framesOk
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrh.framesOk
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Ldur.framesOk
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Stur.framesOk
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldur.framesOk
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurb.framesOk
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurh.framesOk
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursb.framesOk
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursh.framesOk
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursw.framesOk
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Prfum.framesOk
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Stur.framesOk
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturb.framesOk
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturh.framesOk
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Madd.framesOk
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Msub.framesOk
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaVector.framesOk
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsVector.framesOk
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaElement.framesOk
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsElement.framesOk
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movk.framesOk
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movn.framesOk
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movz.framesOk
  | mrs_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_reg_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_imm_aarch64_instrs_system_register_cpsr, _, h => nomatch h
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.MulVector.framesOk
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.PmulVector.framesOk
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MulElement.framesOk
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, _, h
    => by cases h; exact Forms.VectorLogical.Not.framesOk
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacda.framesOk
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacdb.framesOk
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src, _, h
    => by cases h; exact Forms.IntegerPac.Pacga.framesOk
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacia.framesOk
  | pacia_aarch64_instrs_integer_pac_pacia_hint, _, h
    => by cases h; exact Forms.System.PaciaHint.framesOk
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacib.framesOk
  | pacib_aarch64_instrs_integer_pac_pacib_hint, _, h
    => by cases h; exact Forms.System.PacibHint.framesOk
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly, _, h
    => by cases h; exact Forms.Crypto.PMULL.framesOk
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.PrfmImm.framesOk
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, _, h
    => by cases h; exact Forms.Crypto.RAX1.framesOk
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit, _, h
    => by cases h; exact Forms.VectorArithmetic.Rbit.framesOk
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit, _, h
    => by cases h; exact Forms.Reversal.Rbit.framesOk
  | rev_aarch64_instrs_integer_arithmetic_rev, _, h => by cases h; exact Forms.Reversal.Rev.framesOk
  | rev16_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev16.framesOk
  | rev32_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev32.framesOk
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev16.framesOk
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev32.framesOk
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev64.framesOk
  | rmif_aarch64_instrs_integer_flags_rmif, _, h
    => by cases h; exact Forms.FlagManipulate.Rmif.framesOk
  | rprfm_reg_aarch64_instrs_memory_single_general_range, _, h
    => by cases h; exact Forms.LoadStore.Rprfm.framesOk
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Rshrn.framesOk
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Shrn.framesOk
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabaVector.framesOk
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdVector.framesOk
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabaVector.framesOk
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdVector.framesOk
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabalVector.framesOk
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdlVector.framesOk
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabalVector.framesOk
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdlVector.framesOk
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Sadalp.framesOk
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlp.framesOk
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uadalp.framesOk
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlp.framesOk
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddl.framesOk
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubl.framesOk
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddl.framesOk
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubl.framesOk
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlv.framesOk
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlv.framesOk
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddw.framesOk
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubw.framesOk
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddw.framesOk
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubw.framesOk
  | sb_aarch64_instrs_system_barriers_sb, _, h => by cases h; exact Forms.System.Sb.framesOk
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.framesOk
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.framesOk
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.framesOk
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.framesOk
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.framesOk
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.framesOk
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.framesOk
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.framesOk
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.framesOk
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.framesOk
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.framesOk
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.framesOk
  | sdiv_aarch64_instrs_integer_arithmetic_div, _, h => by cases h; exact Forms.Divide.Sdiv.framesOk
  | udiv_aarch64_instrs_integer_arithmetic_div, _, h => by cases h; exact Forms.Divide.Udiv.framesOk
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotVector.framesOk
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotVector.framesOk
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotElement.framesOk
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotElement.framesOk
  | setf_aarch64_instrs_integer_flags_setf, _, h
    => by cases h; exact Forms.FlagManipulate.Setf.framesOk
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, _, h
    => by cases h; exact Forms.Crypto.SHA1C.framesOk
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, _, h
    => by cases h; exact Forms.Crypto.SHA1H.framesOk
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, _, h
    => by cases h; exact Forms.Crypto.SHA1M.framesOk
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, _, h
    => by cases h; exact Forms.Crypto.SHA1P.framesOk
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA1SU0.framesOk
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA1SU1.framesOk
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H.framesOk
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H2.framesOk
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA256SU0.framesOk
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA256SU1.framesOk
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, _, h
    => by cases h; exact Forms.Crypto.SHA512H.framesOk
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, _, h
    => by cases h; exact Forms.Crypto.SHA512H2.framesOk
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, _, h
    => by cases h; exact Forms.Crypto.SHA512SU0.framesOk
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, _, h
    => by cases h; exact Forms.Crypto.SHA512SU1.framesOk
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.ShaddVector.framesOk
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.UhaddVector.framesOk
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlScalar.framesOk
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlVector.framesOk
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift, _, h
    => by cases h; exact Forms.VectorArithmetic.Shll.framesOk
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.ShsubVector.framesOk
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.UhsubVector.framesOk
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliScalar.framesOk
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliVector.framesOk
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW1.framesOk
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW2.framesOk
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, _, h
    => by cases h; exact Forms.Crypto.SM3SS1.framesOk
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, _, h
    => by cases h; exact Forms.Crypto.SM3TT1A.framesOk
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, _, h
    => by cases h; exact Forms.Crypto.SM3TT1B.framesOk
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, _, h
    => by cases h; exact Forms.Crypto.SM3TT2A.framesOk
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, _, h
    => by cases h; exact Forms.Crypto.SM3TT2B.framesOk
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, _, h
    => by cases h; exact Forms.Crypto.SM4E.framesOk
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, _, h
    => by cases h; exact Forms.Crypto.SM4EKEY.framesOk
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Smaddl.framesOk
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Smsubl.framesOk
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Umaddl.framesOk
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Umsubl.framesOk
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg, _, h
    => by cases h; exact Forms.Cssc.Smax.framesOk
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SmaxVector.framesOk
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SminVector.framesOk
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UmaxVector.framesOk
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UminVector.framesOk
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxp.framesOk
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminp.framesOk
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxp.framesOk
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminp.framesOk
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxv.framesOk
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminv.framesOk
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxv.framesOk
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminv.framesOk
  | smc_aarch64_instrs_system_exceptions_runtime_smc, _, h
    => by cases h; exact Forms.System.Smc.framesOk
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg, _, h
    => by cases h; exact Forms.Cssc.Smin.framesOk
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalVector.framesOk
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslVector.framesOk
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalVector.framesOk
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslVector.framesOk
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalElement.framesOk
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslElement.framesOk
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalElement.framesOk
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslElement.framesOk
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, _, h
    => by cases h; exact Forms.VectorTransfer.Smov.framesOk
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Smulh.framesOk
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Umulh.framesOk
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullVector.framesOk
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullVector.framesOk
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullElement.framesOk
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullElement.framesOk
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsScalar.framesOk
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsVector.framesOk
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegScalar.framesOk
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegVector.framesOk
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddScalar.framesOk
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddVector.framesOk
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddScalar.framesOk
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddVector.framesOk
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedScalar.framesOk
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedVector.framesOk
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedScalar.framesOk
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedVector.framesOk
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalScalar.framesOk
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalVector.framesOk
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslScalar.framesOk
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslVector.framesOk
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhScalar.framesOk
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhVector.framesOk
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhScalar.framesOk
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhVector.framesOk
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementScalar.framesOk
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementVector.framesOk
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementScalar.framesOk
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementVector.framesOk
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullScalar.framesOk
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullVector.framesOk
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedScalar.framesOk
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedVector.framesOk
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahScalar.framesOk
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahVector.framesOk
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshScalar.framesOk
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshVector.framesOk
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementScalar.framesOk
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementVector.framesOk
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementScalar.framesOk
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementVector.framesOk
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlScalar.framesOk
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlVector.framesOk
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlScalar.framesOk
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlVector.framesOk
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlScalar.framesOk
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlVector.framesOk
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlScalar.framesOk
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlVector.framesOk
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlScalar.framesOk
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlVector.framesOk
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlScalar.framesOk
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlVector.framesOk
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlScalar.framesOk
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlVector.framesOk
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshlScalar.framesOk
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushl.framesOk
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnScalar.framesOk
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnVector.framesOk
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnScalar.framesOk
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnVector.framesOk
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnScalar.framesOk
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnVector.framesOk
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnScalar.framesOk
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnVector.framesOk
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunScalar.framesOk
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunVector.framesOk
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunScalar.framesOk
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunVector.framesOk
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateScalar.framesOk
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateVector.framesOk
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateScalar.framesOk
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateVector.framesOk
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateScalar.framesOk
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateVector.framesOk
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubScalar.framesOk
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubVector.framesOk
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubScalar.framesOk
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubVector.framesOk
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnScalar.framesOk
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnVector.framesOk
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnScalar.framesOk
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnVector.framesOk
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunScalar.framesOk
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunVector.framesOk
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.SrhaddVector.framesOk
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.UrhaddVector.framesOk
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriScalar.framesOk
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriVector.framesOk
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrScalar.framesOk
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrVector.framesOk
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraScalar.framesOk
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraVector.framesOk
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrScalar.framesOk
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrVector.framesOk
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraScalar.framesOk
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraVector.framesOk
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrScalar.framesOk
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrVector.framesOk
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraScalar.framesOk
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraVector.framesOk
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrScalar.framesOk
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrVector.framesOk
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraScalar.framesOk
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraVector.framesOk
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Sshll.framesOk
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushll.framesOk
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b, _, h
    => by cases h; exact Forms.LoadStore.St64b.framesOk
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv, _, h
    => by cases h; exact Forms.LoadStore.St64bv.framesOk
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0, _, h
    => by cases h; exact Forms.LoadStore.St64bv0.framesOk
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress, _, h
    => by cases h; exact Forms.SubtractPointer.Subp.framesOk
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, _, h
    => by cases h; exact Forms.SubtractPointer.Subps.framesOk
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SudotElement.framesOk
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotElement.framesOk
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddScalar.framesOk
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddVector.framesOk
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddScalar.framesOk
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddVector.framesOk
  | svc_aarch64_instrs_system_exceptions_runtime_svc, _, h
    => by cases h; exact Forms.System.Svc.framesOk
  | swp_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWP.framesOk
  | swpb_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPB.framesOk
  | swph_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPH.framesOk
  | swpp_aarch64_instrs_memory_atomicops_swp_128, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPP.framesOk
  | sys_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysl_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysp_aarch64_instrs_system_sysops_128, _, h => nomatch h
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbl.framesOk
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbx.framesOk
  | tbnz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBNZ.framesOk
  | tbz_aarch64_instrs_branch_conditional_test, _, h => by cases h; exact Forms.Branch.TBZ.framesOk
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn1.framesOk
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn2.framesOk
  | udf_perm_undef_aarch64_instrs_udf, _, h => by cases h; exact Forms.System.Udf.framesOk
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg, _, h
    => by cases h; exact Forms.Cssc.Umax.framesOk
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg, _, h
    => by cases h; exact Forms.Cssc.Umin.framesOk
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, _, h
    => by cases h; exact Forms.VectorTransfer.Umov.framesOk
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Urecpe.framesOk
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Ursqrte.framesOk
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp1.framesOk
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp2.framesOk
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, h => nomatch h
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, h => nomatch h
  | xaflag_aarch64_instrs_integer_flags_xaflag, _, h
    => by cases h; exact Forms.FlagManipulate.Xaflag.framesOk
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, _, h
    => by cases h; exact Forms.Crypto.XAR.framesOk
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Xpac.framesOk
  | xpac_aarch64_instrs_integer_pac_strip_hint, _, h
    => by cases h; exact Forms.System.XpacHint.framesOk
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat, _, h
    => by cases h; exact Forms.VectorArithmetic.Xtn.framesOk
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip1.framesOk
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip2.framesOk
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Smmla.framesOk
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Ummla.framesOk
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Usmmla.framesOk
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotVector.framesOk
  | CNTD_R_S__, _, h => by cases h; exact Forms.Sve.Cntd.framesOk
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fadd.framesOk
  | fdiv_float_aarch64_instrs_float_arithmetic_div, _, h
    => by cases h; exact Forms.ScalarFP.Fdiv.framesOk
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fmadd.framesOk
  | fmax_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmax.framesOk
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmaxnm.framesOk
  | fmin_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmin.framesOk
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fminnm.framesOk
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fmsub.framesOk
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.Fmul.framesOk
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmadd.framesOk
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmsub.framesOk
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmul.framesOk
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary, _, h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fsub.framesOk

end IsaWitness.Forms
end
