module
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Forms.AddSubCarry.Draws0
public import IsaWitness.Forms.AddSubExtend.Draws0
public import IsaWitness.Forms.AddSubImm.Draws0
public import IsaWitness.Forms.AddSubShift.Draws0
public import IsaWitness.Forms.AddressRelative.Draws0
public import IsaWitness.Forms.Bitfield.Draws0
public import IsaWitness.Forms.Branch.Draws0_0
public import IsaWitness.Forms.Branch.Draws0_1
public import IsaWitness.Forms.Conditional.Draws0
public import IsaWitness.Forms.Crc.Draws0
public import IsaWitness.Forms.Crypto.Draws0_0
public import IsaWitness.Forms.Crypto.Draws0_1
public import IsaWitness.Forms.Crypto.Draws0_2
public import IsaWitness.Forms.Cssc.Draws0
public import IsaWitness.Forms.Divide.Draws0
public import IsaWitness.Forms.Extract.Draws0
public import IsaWitness.Forms.FlagManipulate.Draws0
public import IsaWitness.Forms.IntegerPac.Draws0
public import IsaWitness.Forms.LeadingCount.Draws0
public import IsaWitness.Forms.LoadStore.Draws0_0
public import IsaWitness.Forms.LoadStore.Draws0_1
public import IsaWitness.Forms.LoadStore.Draws0_2
public import IsaWitness.Forms.LoadStore.Draws0_3
public import IsaWitness.Forms.LoadStore.Draws0_4
public import IsaWitness.Forms.LoadStore.Draws0_5
public import IsaWitness.Forms.LoadStore.Draws0_6
public import IsaWitness.Forms.LoadStore.Draws0_7
public import IsaWitness.Forms.LoadStore.Draws1_0
public import IsaWitness.Forms.LoadStore.Draws1_1
public import IsaWitness.Forms.LoadStore.Draws1_2
public import IsaWitness.Forms.LoadStore.Draws1_3
public import IsaWitness.Forms.LoadStore.Draws1_4
public import IsaWitness.Forms.LogicalImm.Draws0
public import IsaWitness.Forms.LogicalShift.Draws0
public import IsaWitness.Forms.MoveWide.Draws0
public import IsaWitness.Forms.Multiply.Draws0
public import IsaWitness.Forms.MultiplySubLong.Draws0
public import IsaWitness.Forms.Reversal.Draws0
public import IsaWitness.Forms.ScalarFP.Draws0_0
public import IsaWitness.Forms.ScalarFP.Draws0_1
public import IsaWitness.Forms.ScalarFP.Draws0_2
public import IsaWitness.Forms.ScalarFP.Draws0_3
public import IsaWitness.Forms.ScalarFP.Draws0_4
public import IsaWitness.Forms.ScalarFP.Draws0_5
public import IsaWitness.Forms.ScalarFP.Draws0_6
public import IsaWitness.Forms.ScalarFP.Draws0_7
public import IsaWitness.Forms.ScalarFP.Draws1_0
public import IsaWitness.Forms.ScalarFP.Draws1_1
public import IsaWitness.Forms.ScalarFP.Draws1_2
public import IsaWitness.Forms.ScalarFP.Draws1_3
public import IsaWitness.Forms.SimdFpImmediate.Draws0
public import IsaWitness.Forms.SimdFpLiteral.Draws0
public import IsaWitness.Forms.SimdFpOrdered.Draws0
public import IsaWitness.Forms.SimdFpPair.Draws0
public import IsaWitness.Forms.SimdFpRegister.Draws0
public import IsaWitness.Forms.SimdFpUnsigned.Draws0
public import IsaWitness.Forms.SimdStructure.Draws0_0
public import IsaWitness.Forms.SimdStructure.Draws0_1
public import IsaWitness.Forms.SimdStructure.Draws0_2
public import IsaWitness.Forms.SimdStructure.Draws0_3
public import IsaWitness.Forms.SubtractPointer.Draws0
public import IsaWitness.Forms.Sve.Draws0
public import IsaWitness.Forms.System.Draws0_0
public import IsaWitness.Forms.System.Draws0_1
public import IsaWitness.Forms.System.Draws0_2
public import IsaWitness.Forms.VariableShift.Draws0
public import IsaWitness.Forms.VectorArithmetic.Draws0_0
public import IsaWitness.Forms.VectorArithmetic.Draws0_1
public import IsaWitness.Forms.VectorArithmetic.Draws0_2
public import IsaWitness.Forms.VectorArithmetic.Draws0_3
public import IsaWitness.Forms.VectorArithmetic.Draws0_4
public import IsaWitness.Forms.VectorArithmetic.Draws0_5
public import IsaWitness.Forms.VectorArithmetic.Draws0_6
public import IsaWitness.Forms.VectorArithmetic.Draws0_7
public import IsaWitness.Forms.VectorArithmetic.Draws1_0
public import IsaWitness.Forms.VectorArithmetic.Draws1_1
public import IsaWitness.Forms.VectorArithmetic.Draws1_2
public import IsaWitness.Forms.VectorArithmetic.Draws1_3
public import IsaWitness.Forms.VectorArithmetic.Draws1_4
public import IsaWitness.Forms.VectorArithmetic.Draws1_5
public import IsaWitness.Forms.VectorArithmetic.Draws1_6
public import IsaWitness.Forms.VectorArithmetic.Draws1_7
public import IsaWitness.Forms.VectorArithmetic.Draws2_0
public import IsaWitness.Forms.VectorArithmetic.Draws2_1
public import IsaWitness.Forms.VectorArithmetic.Draws2_2
public import IsaWitness.Forms.VectorArithmetic.Draws2_3
public import IsaWitness.Forms.VectorLogical.Draws0_0
public import IsaWitness.Forms.VectorLogical.Draws0_1
public import IsaWitness.Forms.VectorPermute.Draws0
public import IsaWitness.Forms.VectorTransfer.Draws0

/-! Dispatch of the per-form draw-safety facts over `Export.data` (gen_export.py, D852). -/

public section
set_option autoImplicit false
namespace IsaWitness.Forms
open IsaWitness.Std IsaWitness.Forms.Impl

open Form in
theorem Export.drawsSafe_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.AllProgs (·.DrawsSafe)
  | abs_aarch64_instrs_integer_arithmetic_unary_abs, _, h
    => by cases h; exact Forms.Cssc.Abs.drawsSafe_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsScalar.drawsSafe_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AbsVector.drawsSafe_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegScalar.drawsSafe_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.NegVector.drawsSafe_ok
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adc.drawsSafe_ok
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Adcs.drawsSafe_ok
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbc.drawsSafe_ok
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact Forms.AddSubCarry.Sbcs.drawsSafe_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddScalar.drawsSafe_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddVector.drawsSafe_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubScalar.drawsSafe_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SubVector.drawsSafe_ok
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Add.drawsSafe_ok
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Adds.drawsSafe_ok
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Sub.drawsSafe_ok
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact Forms.AddSubShift.Subs.drawsSafe_ok
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Add.drawsSafe_ok
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Adds.drawsSafe_ok
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Sub.drawsSafe_ok
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact Forms.AddSubImm.Subs.drawsSafe_ok
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Add.drawsSafe_ok
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Adds.drawsSafe_ok
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Sub.drawsSafe_ok
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact Forms.AddSubExtend.Subs.drawsSafe_ok
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Addhn.drawsSafe_ok
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Raddhn.drawsSafe_ok
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Rsubhn.drawsSafe_ok
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact Forms.VectorArithmetic.Subhn.drawsSafe_ok
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpVector.drawsSafe_ok
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.AddpScalar.drawsSafe_ok
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Addv.drawsSafe_ok
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adr.drawsSafe_ok
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact Forms.AddressRelative.Adrp.drawsSafe_ok
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESD.drawsSafe_ok
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact Forms.Crypto.AESE.drawsSafe_ok
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESIMC.drawsSafe_ok
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact Forms.Crypto.AESMC.drawsSafe_ok
  | and_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.And.drawsSafe_ok
  | ands_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Ands.drawsSafe_ok
  | eor_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Eor.drawsSafe_ok
  | orr_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact Forms.LogicalImm.Orr.drawsSafe_ok
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.And.drawsSafe_ok
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.BicReg.drawsSafe_ok
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.Orn.drawsSafe_ok
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact Forms.VectorLogical.OrrReg.drawsSafe_ok
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.And.drawsSafe_ok
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Ands.drawsSafe_ok
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bic.drawsSafe_ok
  | bics_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Bics.drawsSafe_ok
  | eon_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eon.drawsSafe_ok
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Eor.drawsSafe_ok
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orn.drawsSafe_ok
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact Forms.LogicalShift.Orr.drawsSafe_ok
  | asrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Asrv.drawsSafe_ok
  | lslv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lslv.drawsSafe_ok
  | lsrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Lsrv.drawsSafe_ok
  | rorv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact Forms.VariableShift.Rorv.drawsSafe_ok
  | autda_aarch64_instrs_integer_pac_autda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autda.drawsSafe_ok
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autdb.drawsSafe_ok
  | autia_aarch64_instrs_integer_pac_autia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autia.drawsSafe_ok
  | autia_aarch64_instrs_integer_pac_autia_hint, _, h
    => by cases h; exact Forms.System.Autia.drawsSafe_ok
  | autib_aarch64_instrs_integer_pac_autib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Autib.drawsSafe_ok
  | autib_aarch64_instrs_integer_pac_autib_hint, _, h
    => by cases h; exact Forms.System.Autib.drawsSafe_ok
  | axflag_aarch64_instrs_integer_flags_axflag, _, h
    => by cases h; exact Forms.FlagManipulate.Axflag.drawsSafe_ok
  | b_uncond_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.B.drawsSafe_ok
  | bl_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact Forms.Branch.BL.drawsSafe_ok
  | b_cond_aarch64_instrs_branch_conditional_cond, _, h
    => by cases h; exact Forms.Branch.BCond.drawsSafe_ok
  | bc_cond_aarch64_instrs_branch_conditional_hinted, _, h
    => by cases h; exact Forms.Branch.BCCond.drawsSafe_ok
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, _, h
    => by cases h; exact Forms.Crypto.BCAX.drawsSafe_ok
  | bfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Bfm.drawsSafe_ok
  | sbfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Sbfm.drawsSafe_ok
  | ubfm_aarch64_instrs_integer_bitfield, _, h => by cases h; exact Forms.Bitfield.Ubfm.drawsSafe_ok
  | bic_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.BicImm.drawsSafe_ok
  | movi_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Movi.drawsSafe_ok
  | mvni_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.Mvni.drawsSafe_ok
  | orr_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.OrrImm.drawsSafe_ok
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bif.drawsSafe_ok
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bit.drawsSafe_ok
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Bsl.drawsSafe_ok
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact Forms.VectorLogical.Eor.drawsSafe_ok
  | blr_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLR.drawsSafe_ok
  | blra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BLRA.drawsSafe_ok
  | br_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BR.drawsSafe_ok
  | bra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.BRA.drawsSafe_ok
  | ret_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RET.drawsSafe_ok
  | reta_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact Forms.Branch.RETA.drawsSafe_ok
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint, _, h
    => by cases h; exact Forms.System.Brk.drawsSafe_ok
  | bti_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.BTI.drawsSafe_ok
  | chkfeat_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Chkfeat.drawsSafe_ok
  | clrbhb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Clrbhb.drawsSafe_ok
  | csdb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Csdb.drawsSafe_ok
  | dgh_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Dgh.drawsSafe_ok
  | esb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Esb.drawsSafe_ok
  | gcsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.Branch.GCSB.drawsSafe_ok
  | hint_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Hint.drawsSafe_ok
  | nop_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Nop.drawsSafe_ok
  | psb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Psb.drawsSafe_ok
  | sev_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sev.drawsSafe_ok
  | sevl_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Sevl.drawsSafe_ok
  | tsb_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Tsb.drawsSafe_ok
  | wfe_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfe.drawsSafe_ok
  | wfi_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Wfi.drawsSafe_ok
  | yield_aarch64_instrs_system_hints, _, h => by cases h; exact Forms.System.Yield.drawsSafe_ok
  | cas_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CAS.drawsSafe_ok
  | casb_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASB.drawsSafe_ok
  | cash_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact Forms.LoadStore.Atomic.CASH.drawsSafe_ok
  | cbnz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBNZ.drawsSafe_ok
  | cbz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact Forms.Branch.CBZ.drawsSafe_ok
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmnReg.drawsSafe_ok
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact Forms.Conditional.CcmpReg.drawsSafe_ok
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmnImm.drawsSafe_ok
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact Forms.Conditional.CcmpImm.drawsSafe_ok
  | cfinv_aarch64_instrs_integer_flags_cfinv, _, h
    => by cases h; exact Forms.FlagManipulate.Cfinv.drawsSafe_ok
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Cls.drawsSafe_ok
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact Forms.VectorArithmetic.Clz.drawsSafe_ok
  | cls_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Cls.drawsSafe_ok
  | clz_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact Forms.LeadingCount.Clz.drawsSafe_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZeroScalar.drawsSafe_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqZero.drawsSafe_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZeroScalar.drawsSafe_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeZero.drawsSafe_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZeroScalar.drawsSafe_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtZero.drawsSafe_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZeroScalar.drawsSafe_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmleZero.drawsSafe_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqRegScalar.drawsSafe_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmeqReg.drawsSafe_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmtstScalar.drawsSafe_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmtst.drawsSafe_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeRegScalar.drawsSafe_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgeReg.drawsSafe_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtRegScalar.drawsSafe_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmgtReg.drawsSafe_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhiScalar.drawsSafe_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhi.drawsSafe_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmhsScalar.drawsSafe_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Cmhs.drawsSafe_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZeroScalar.drawsSafe_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.CmltZero.drawsSafe_ok
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.Cssc.Cnt.drawsSafe_ok
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt, _, h
    => by cases h; exact Forms.VectorArithmetic.Cnt.drawsSafe_ok
  | crc32_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32.drawsSafe_ok
  | crc32c_aarch64_instrs_integer_crc, _, h => by cases h; exact Forms.Crc.Crc32c.drawsSafe_ok
  | csel_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csel.drawsSafe_ok
  | csinc_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinc.drawsSafe_ok
  | csinv_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csinv.drawsSafe_ok
  | csneg_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact Forms.Conditional.Csneg.drawsSafe_ok
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz, _, h
    => by cases h; exact Forms.Cssc.Ctz.drawsSafe_ok
  | dcps1_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps2_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dcps3_aarch64_instrs_system_exceptions_debug_exception, _, h => nomatch h
  | dmb_aarch64_instrs_system_barriers_dmb, _, h => by cases h; exact Forms.System.Dmb.drawsSafe_ok
  | drps_aarch64_instrs_branch_unconditional_dret, _, h
    => by cases h; exact Forms.Branch.DRPS.drawsSafe_ok
  | dsb_aarch64_instrs_system_barriers_dsb, _, h => by cases h; exact Forms.System.Dsb.drawsSafe_ok
  | dsb_aarch64_instrs_system_barriers_dsb_nxs, _, h
    => by cases h; exact Forms.System.DsbNxs.drawsSafe_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, _, h
    => by cases h; exact Forms.VectorTransfer.DupScalar.drawsSafe_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, _, h
    => by cases h; exact Forms.VectorTransfer.DupVector.drawsSafe_ok
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, _, h
    => by cases h; exact Forms.VectorTransfer.DupGeneral.drawsSafe_ok
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, _, h
    => by cases h; exact Forms.Crypto.EOR3.drawsSafe_ok
  | eret_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERET.drawsSafe_ok
  | ereta_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact Forms.Branch.ERETA.drawsSafe_ok
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, _, h
    => by cases h; exact Forms.VectorPermute.Ext.drawsSafe_ok
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate, _, h
    => by cases h; exact Forms.Extract.Extr.drawsSafe_ok
  | fabs_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fabs.drawsSafe_ok
  | fmov_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fmov.drawsSafe_ok
  | fneg_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact Forms.ScalarFP.Fneg.drawsSafe_ok
  | fccmp_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmp.drawsSafe_ok
  | fccmpe_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact Forms.ScalarFP.Fccmpe.drawsSafe_ok
  | fcmp_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmp.drawsSafe_ok
  | fcmpe_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact Forms.ScalarFP.Fcmpe.drawsSafe_ok
  | fcsel_float_aarch64_instrs_float_move_fp_select, _, h
    => by cases h; exact Forms.ScalarFP.Fcsel.drawsSafe_ok
  | fcvt_float_aarch64_instrs_float_convert_fp, _, h
    => by cases h; exact Forms.ScalarFP.Fcvt.drawsSafe_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfScalar.drawsSafe_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullScalar.drawsSafe_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasHalfVector.drawsSafe_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtasFullVector.drawsSafe_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfScalar.drawsSafe_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullScalar.drawsSafe_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauHalfVector.drawsSafe_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtauFullVector.drawsSafe_ok
  | fcvtas_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtas.drawsSafe_ok
  | fcvtau_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtau.drawsSafe_ok
  | fcvtms_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtms.drawsSafe_ok
  | fcvtmu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtmu.drawsSafe_ok
  | fcvtns_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtns.drawsSafe_ok
  | fcvtnu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtnu.drawsSafe_ok
  | fcvtps_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtps.drawsSafe_ok
  | fcvtpu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtpu.drawsSafe_ok
  | fcvtzs_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzs.drawsSafe_ok
  | fcvtzu_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtzu.drawsSafe_ok
  | fjcvtzs_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Fjcvtzs.drawsSafe_ok
  | fmov_float_gen_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.FmovGen.drawsSafe_ok
  | scvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Scvtf.drawsSafe_ok
  | ucvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact Forms.ScalarFP.Ucvtf.drawsSafe_ok
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtl.drawsSafe_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfScalar.drawsSafe_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullScalar.drawsSafe_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsHalfVector.drawsSafe_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmsFullVector.drawsSafe_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfScalar.drawsSafe_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullScalar.drawsSafe_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuHalfVector.drawsSafe_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtmuFullVector.drawsSafe_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfScalar.drawsSafe_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullScalar.drawsSafe_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsHalfVector.drawsSafe_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnsFullVector.drawsSafe_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfScalar.drawsSafe_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullScalar.drawsSafe_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuHalfVector.drawsSafe_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtnuFullVector.drawsSafe_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfScalar.drawsSafe_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullScalar.drawsSafe_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsHalfVector.drawsSafe_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpsFullVector.drawsSafe_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfScalar.drawsSafe_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullScalar.drawsSafe_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuHalfVector.drawsSafe_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtpuFullVector.drawsSafe_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfScalar.drawsSafe_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullScalar.drawsSafe_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsHalfVector.drawsSafe_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzsFullVector.drawsSafe_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfScalar.drawsSafe_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullScalar.drawsSafe_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuHalfVector.drawsSafe_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtzuFullVector.drawsSafe_ok
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow, _, h
    => by cases h; exact Forms.ScalarFP.Fcvtn.drawsSafe_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnScalar.drawsSafe_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd, _, h
    => by cases h; exact Forms.ScalarFP.FcvtxnVector.drawsSafe_ok
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzs.drawsSafe_ok
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.ToIntScaled.Fcvtzu.drawsSafe_ok
  | scvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Scvtf.drawsSafe_ok
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact Forms.ScalarFP.FromIntScaled.Ucvtf.drawsSafe_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.drawsSafe_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.drawsSafe_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.drawsSafe_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.drawsSafe_ok
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi, _, h
    => by cases h; exact Forms.VectorLogical.FmovHalfImmediate.drawsSafe_ok
  | fmov_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact Forms.VectorLogical.FmovImmediate.drawsSafe_ok
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm, _, h
    => by cases h; exact Forms.ScalarFP.FmovImm.drawsSafe_ok
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32x.drawsSafe_ok
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint32z.drawsSafe_ok
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64x.drawsSafe_ok
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegralN.Frint64z.drawsSafe_ok
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.drawsSafe_ok
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.drawsSafe_ok
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.drawsSafe_ok
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.drawsSafe_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.drawsSafe_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintAVector.drawsSafe_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.drawsSafe_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintIVector.drawsSafe_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.drawsSafe_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintMVector.drawsSafe_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.drawsSafe_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintNVector.drawsSafe_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.drawsSafe_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintPVector.drawsSafe_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.drawsSafe_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintXVector.drawsSafe_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.drawsSafe_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact Forms.ScalarFP.SimdRoundIntegral.FrintZVector.drawsSafe_ok
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintA.drawsSafe_ok
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintI.drawsSafe_ok
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintM.drawsSafe_ok
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintN.drawsSafe_ok
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintP.drawsSafe_ok
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintX.drawsSafe_ok
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact Forms.ScalarFP.ScalarRoundIntegral.FrintZ.drawsSafe_ok
  | hlt_aarch64_instrs_system_exceptions_debug_halt, _, h
    => by cases h; exact Forms.System.Hlt.drawsSafe_ok
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc, _, h
    => by cases h; exact Forms.System.Hvc.drawsSafe_ok
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsVector.drawsSafe_ok
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, _, h
    => by cases h; exact Forms.VectorTransfer.InsGeneral.drawsSafe_ok
  | isb_aarch64_instrs_system_barriers_isb, _, h => by cases h; exact Forms.System.Isb.drawsSafe_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Lane.drawsSafe_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1LanePost.drawsSafe_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1Replicate.drawsSafe_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1ReplicatePost.drawsSafe_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Lane.drawsSafe_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2LanePost.drawsSafe_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2Replicate.drawsSafe_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2ReplicatePost.drawsSafe_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Lane.drawsSafe_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3LanePost.drawsSafe_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3Replicate.drawsSafe_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3ReplicatePost.drawsSafe_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Lane.drawsSafe_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4LanePost.drawsSafe_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4Replicate.drawsSafe_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4ReplicatePost.drawsSafe_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1Lane.drawsSafe_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1LanePost.drawsSafe_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2Lane.drawsSafe_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2LanePost.drawsSafe_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3Lane.drawsSafe_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3LanePost.drawsSafe_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4Lane.drawsSafe_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4LanePost.drawsSafe_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld1.drawsSafe_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld1MultiplePost.drawsSafe_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld2.drawsSafe_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld2MultiplePost.drawsSafe_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld3.drawsSafe_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld3MultiplePost.drawsSafe_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.Ld4.drawsSafe_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.Ld4MultiplePost.drawsSafe_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St1.drawsSafe_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St1MultiplePost.drawsSafe_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St2.drawsSafe_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St2MultiplePost.drawsSafe_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St3.drawsSafe_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St3MultiplePost.drawsSafe_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact Forms.SimdStructure.St4.drawsSafe_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact Forms.SimdStructure.St4MultiplePost.drawsSafe_ok
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc, _, h
    => by cases h; exact Forms.LoadStore.Ld64b.drawsSafe_ok
  | ldadd_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADD.drawsSafe_ok
  | ldaddb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDB.drawsSafe_ok
  | ldaddh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDADDH.drawsSafe_ok
  | ldclr_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLR.drawsSafe_ok
  | ldclrb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRB.drawsSafe_ok
  | ldclrh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRH.drawsSafe_ok
  | ldeor_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEOR.drawsSafe_ok
  | ldeorb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORB.drawsSafe_ok
  | ldeorh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDEORH.drawsSafe_ok
  | ldset_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSET.drawsSafe_ok
  | ldsetb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETB.drawsSafe_ok
  | ldseth_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETH.drawsSafe_ok
  | ldsmax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAX.drawsSafe_ok
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXB.drawsSafe_ok
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMAXH.drawsSafe_ok
  | ldsmin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMIN.drawsSafe_ok
  | ldsminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINB.drawsSafe_ok
  | ldsminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSMINH.drawsSafe_ok
  | ldumax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAX.drawsSafe_ok
  | ldumaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXB.drawsSafe_ok
  | ldumaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMAXH.drawsSafe_ok
  | ldumin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMIN.drawsSafe_ok
  | lduminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINB.drawsSafe_ok
  | lduminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDUMINH.drawsSafe_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR.drawsSafe_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPR_WB.drawsSafe_ok
  | ldaprb_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRB.drawsSafe_ok
  | ldaprh_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPRH.drawsSafe_ok
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPUR.drawsSafe_ok
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURB.drawsSafe_ok
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURH.drawsSafe_ok
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSB.drawsSafe_ok
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSH.drawsSafe_ok
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAPURSW.drawsSafe_ok
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLUR.drawsSafe_ok
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURB.drawsSafe_ok
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLURH.drawsSafe_ok
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Ldapur.drawsSafe_ok
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact Forms.SimdFpOrdered.Stlur.drawsSafe_ok
  | ldar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDAR.drawsSafe_ok
  | ldarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARB.drawsSafe_ok
  | ldarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDARH.drawsSafe_ok
  | ldlar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLAR.drawsSafe_ok
  | ldlarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARB.drawsSafe_ok
  | ldlarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.LDLARH.drawsSafe_ok
  | stllr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLR.drawsSafe_ok
  | stllrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRB.drawsSafe_ok
  | stllrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLLRH.drawsSafe_ok
  | stlr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR.drawsSafe_ok
  | stlr_aarch64_instrs_memory_ordered_writeback, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLR_WB.drawsSafe_ok
  | stlrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRB.drawsSafe_ok
  | stlrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact Forms.LoadStore.Ordered.STLRH.drawsSafe_ok
  | ldaxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXP.drawsSafe_ok
  | ldxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXP.drawsSafe_ok
  | stlxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXP.drawsSafe_ok
  | stxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXP.drawsSafe_ok
  | ldaxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXR.drawsSafe_ok
  | ldaxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRB.drawsSafe_ok
  | ldaxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDAXRH.drawsSafe_ok
  | ldxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXR.drawsSafe_ok
  | ldxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRB.drawsSafe_ok
  | ldxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.LDXRH.drawsSafe_ok
  | stlxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXR.drawsSafe_ok
  | stlxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRB.drawsSafe_ok
  | stlxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STLXRH.drawsSafe_ok
  | stxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXR.drawsSafe_ok
  | stxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRB.drawsSafe_ok
  | stxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact Forms.LoadStore.Exclusive.STXRH.drawsSafe_ok
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDCLRP.drawsSafe_ok
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Ldnp.drawsSafe_ok
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact Forms.LoadStore.Stnp.drawsSafe_ok
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Ldnp.drawsSafe_ok
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact Forms.SimdFpPair.Stnp.drawsSafe_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPost.drawsSafe_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.LdpPre.drawsSafe_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.LdpOffset.drawsSafe_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPost.drawsSafe_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact Forms.SimdFpPair.StpPre.drawsSafe_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact Forms.SimdFpPair.StpOffset.drawsSafe_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPost.drawsSafe_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpPre.drawsSafe_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpOffset.drawsSafe_ok
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPost.drawsSafe_ok
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdpswPre.drawsSafe_ok
  | ldpsw_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.LdpswOffset.drawsSafe_ok
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPost.drawsSafe_ok
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StpPre.drawsSafe_ok
  | stp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact Forms.LoadStore.StpOffset.drawsSafe_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPost.drawsSafe_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.LdrPre.drawsSafe_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Ldr.drawsSafe_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPost.drawsSafe_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.SimdFpImmediate.StrPre.drawsSafe_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact Forms.SimdFpUnsigned.Str.drawsSafe_ok
  | ldr_lit_gen_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrLit.drawsSafe_ok
  | ldrsw_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.LdrswLit.drawsSafe_ok
  | prfm_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact Forms.LoadStore.PrfmLit.drawsSafe_ok
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, _, h
    => by cases h; exact Forms.SimdFpLiteral.drawsSafe_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPost.drawsSafe_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrImmPre.drawsSafe_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrImmU.drawsSafe_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPost.drawsSafe_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmPre.drawsSafe_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrbImmU.drawsSafe_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPost.drawsSafe_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmPre.drawsSafe_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrhImmU.drawsSafe_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPost.drawsSafe_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmPre.drawsSafe_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrsbImmU.drawsSafe_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPost.drawsSafe_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmPre.drawsSafe_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrshImmU.drawsSafe_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPost.drawsSafe_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmPre.drawsSafe_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.LdrswImmU.drawsSafe_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPost.drawsSafe_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrImmPre.drawsSafe_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrImmU.drawsSafe_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPost.drawsSafe_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrbImmPre.drawsSafe_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrbImmU.drawsSafe_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPost.drawsSafe_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact Forms.LoadStore.StrhImmPre.drawsSafe_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.StrhImmU.drawsSafe_ok
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrReg.drawsSafe_ok
  | ldrb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrbReg.drawsSafe_ok
  | ldrh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrhReg.drawsSafe_ok
  | ldrsb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrsbReg.drawsSafe_ok
  | ldrsh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrshReg.drawsSafe_ok
  | ldrsw_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.LdrswReg.drawsSafe_ok
  | prfm_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.PrfmReg.drawsSafe_ok
  | str_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrReg.drawsSafe_ok
  | strb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrbReg.drawsSafe_ok
  | strh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact Forms.LoadStore.StrhReg.drawsSafe_ok
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Ldr.drawsSafe_ok
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact Forms.SimdFpRegister.Str.drawsSafe_ok
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac, _, h
    => by cases h; exact Forms.LoadStore.Ldra.drawsSafe_ok
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.LDSETP.drawsSafe_ok
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtr.drawsSafe_ok
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrb.drawsSafe_ok
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrh.drawsSafe_ok
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsb.drawsSafe_ok
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsh.drawsSafe_ok
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Ldtrsw.drawsSafe_ok
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttr.drawsSafe_ok
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrb.drawsSafe_ok
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact Forms.LoadStore.Sttrh.drawsSafe_ok
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Ldur.drawsSafe_ok
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.SimdFpImmediate.Stur.drawsSafe_ok
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldur.drawsSafe_ok
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurb.drawsSafe_ok
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldurh.drawsSafe_ok
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursb.drawsSafe_ok
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursh.drawsSafe_ok
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Ldursw.drawsSafe_ok
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Prfum.drawsSafe_ok
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Stur.drawsSafe_ok
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturb.drawsSafe_ok
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact Forms.LoadStore.Sturh.drawsSafe_ok
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Madd.drawsSafe_ok
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact Forms.Multiply.Msub.drawsSafe_ok
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaVector.drawsSafe_ok
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsVector.drawsSafe_ok
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlaElement.drawsSafe_ok
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MlsElement.drawsSafe_ok
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movk.drawsSafe_ok
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movn.drawsSafe_ok
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact Forms.MoveWide.Movz.drawsSafe_ok
  | mrs_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_reg_aarch64_instrs_system_register_system, _, h => nomatch h
  | msr_imm_aarch64_instrs_system_register_cpsr, _, h => nomatch h
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.MulVector.drawsSafe_ok
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact Forms.VectorArithmetic.PmulVector.drawsSafe_ok
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int, _, h
    => by cases h; exact Forms.VectorArithmetic.MulElement.drawsSafe_ok
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, _, h
    => by cases h; exact Forms.VectorLogical.Not.drawsSafe_ok
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacda.drawsSafe_ok
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacdb.drawsSafe_ok
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src, _, h
    => by cases h; exact Forms.IntegerPac.Pacga.drawsSafe_ok
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacia.drawsSafe_ok
  | pacia_aarch64_instrs_integer_pac_pacia_hint, _, h
    => by cases h; exact Forms.System.PaciaHint.drawsSafe_ok
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Pacib.drawsSafe_ok
  | pacib_aarch64_instrs_integer_pac_pacib_hint, _, h
    => by cases h; exact Forms.System.PacibHint.drawsSafe_ok
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly, _, h
    => by cases h; exact Forms.Crypto.PMULL.drawsSafe_ok
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact Forms.LoadStore.PrfmImm.drawsSafe_ok
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, _, h
    => by cases h; exact Forms.Crypto.RAX1.drawsSafe_ok
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit, _, h
    => by cases h; exact Forms.VectorArithmetic.Rbit.drawsSafe_ok
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit, _, h
    => by cases h; exact Forms.Reversal.Rbit.drawsSafe_ok
  | rev_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev.drawsSafe_ok
  | rev16_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev16.drawsSafe_ok
  | rev32_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact Forms.Reversal.Rev32.drawsSafe_ok
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev16.drawsSafe_ok
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev32.drawsSafe_ok
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact Forms.VectorArithmetic.Rev64.drawsSafe_ok
  | rmif_aarch64_instrs_integer_flags_rmif, _, h
    => by cases h; exact Forms.FlagManipulate.Rmif.drawsSafe_ok
  | rprfm_reg_aarch64_instrs_memory_single_general_range, _, h
    => by cases h; exact Forms.LoadStore.Rprfm.drawsSafe_ok
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Rshrn.drawsSafe_ok
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact Forms.VectorArithmetic.Shrn.drawsSafe_ok
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabaVector.drawsSafe_ok
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdVector.drawsSafe_ok
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabaVector.drawsSafe_ok
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdVector.drawsSafe_ok
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabalVector.drawsSafe_ok
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.SabdlVector.drawsSafe_ok
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabalVector.drawsSafe_ok
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact Forms.VectorArithmetic.UabdlVector.drawsSafe_ok
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Sadalp.drawsSafe_ok
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlp.drawsSafe_ok
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uadalp.drawsSafe_ok
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlp.drawsSafe_ok
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddl.drawsSafe_ok
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubl.drawsSafe_ok
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddl.drawsSafe_ok
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubl.drawsSafe_ok
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddlv.drawsSafe_ok
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddlv.drawsSafe_ok
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Saddw.drawsSafe_ok
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Ssubw.drawsSafe_ok
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Uaddw.drawsSafe_ok
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact Forms.VectorArithmetic.Usubw.drawsSafe_ok
  | sb_aarch64_instrs_system_barriers_sb, _, h => by cases h; exact Forms.System.Sb.drawsSafe_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.drawsSafe_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.drawsSafe_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.drawsSafe_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.drawsSafe_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.drawsSafe_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.drawsSafe_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.drawsSafe_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.drawsSafe_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.drawsSafe_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.drawsSafe_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.drawsSafe_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.drawsSafe_ok
  | sdiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Sdiv.drawsSafe_ok
  | udiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact Forms.Divide.Udiv.drawsSafe_ok
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotVector.drawsSafe_ok
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotVector.drawsSafe_ok
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SdotElement.drawsSafe_ok
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UdotElement.drawsSafe_ok
  | setf_aarch64_instrs_integer_flags_setf, _, h
    => by cases h; exact Forms.FlagManipulate.Setf.drawsSafe_ok
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, _, h
    => by cases h; exact Forms.Crypto.SHA1C.drawsSafe_ok
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, _, h
    => by cases h; exact Forms.Crypto.SHA1H.drawsSafe_ok
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, _, h
    => by cases h; exact Forms.Crypto.SHA1M.drawsSafe_ok
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, _, h
    => by cases h; exact Forms.Crypto.SHA1P.drawsSafe_ok
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA1SU0.drawsSafe_ok
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA1SU1.drawsSafe_ok
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H.drawsSafe_ok
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact Forms.Crypto.SHA256H2.drawsSafe_ok
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, _, h
    => by cases h; exact Forms.Crypto.SHA256SU0.drawsSafe_ok
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, _, h
    => by cases h; exact Forms.Crypto.SHA256SU1.drawsSafe_ok
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, _, h
    => by cases h; exact Forms.Crypto.SHA512H.drawsSafe_ok
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, _, h
    => by cases h; exact Forms.Crypto.SHA512H2.drawsSafe_ok
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, _, h
    => by cases h; exact Forms.Crypto.SHA512SU0.drawsSafe_ok
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, _, h
    => by cases h; exact Forms.Crypto.SHA512SU1.drawsSafe_ok
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.ShaddVector.drawsSafe_ok
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact Forms.VectorArithmetic.UhaddVector.drawsSafe_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlScalar.drawsSafe_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.ShlVector.drawsSafe_ok
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift, _, h
    => by cases h; exact Forms.VectorArithmetic.Shll.drawsSafe_ok
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.ShsubVector.drawsSafe_ok
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact Forms.VectorArithmetic.UhsubVector.drawsSafe_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliScalar.drawsSafe_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SliVector.drawsSafe_ok
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW1.drawsSafe_ok
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, _, h
    => by cases h; exact Forms.Crypto.SM3PARTW2.drawsSafe_ok
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, _, h
    => by cases h; exact Forms.Crypto.SM3SS1.drawsSafe_ok
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, _, h
    => by cases h; exact Forms.Crypto.SM3TT1A.drawsSafe_ok
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, _, h
    => by cases h; exact Forms.Crypto.SM3TT1B.drawsSafe_ok
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, _, h
    => by cases h; exact Forms.Crypto.SM3TT2A.drawsSafe_ok
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, _, h
    => by cases h; exact Forms.Crypto.SM3TT2B.drawsSafe_ok
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, _, h
    => by cases h; exact Forms.Crypto.SM4E.drawsSafe_ok
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, _, h
    => by cases h; exact Forms.Crypto.SM4EKEY.drawsSafe_ok
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Smaddl.drawsSafe_ok
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Smsubl.drawsSafe_ok
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.Multiply.Umaddl.drawsSafe_ok
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact Forms.MultiplySubLong.Umsubl.drawsSafe_ok
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg, _, h
    => by cases h; exact Forms.Cssc.Smax.drawsSafe_ok
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SmaxVector.drawsSafe_ok
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.SminVector.drawsSafe_ok
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UmaxVector.drawsSafe_ok
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact Forms.VectorArithmetic.UminVector.drawsSafe_ok
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxp.drawsSafe_ok
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminp.drawsSafe_ok
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxp.drawsSafe_ok
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminp.drawsSafe_ok
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Smaxv.drawsSafe_ok
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Sminv.drawsSafe_ok
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Umaxv.drawsSafe_ok
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact Forms.VectorArithmetic.Uminv.drawsSafe_ok
  | smc_aarch64_instrs_system_exceptions_runtime_smc, _, h
    => by cases h; exact Forms.System.Smc.drawsSafe_ok
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg, _, h
    => by cases h; exact Forms.Cssc.Smin.drawsSafe_ok
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalVector.drawsSafe_ok
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslVector.drawsSafe_ok
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalVector.drawsSafe_ok
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslVector.drawsSafe_ok
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlalElement.drawsSafe_ok
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmlslElement.drawsSafe_ok
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlalElement.drawsSafe_ok
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmlslElement.drawsSafe_ok
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, _, h
    => by cases h; exact Forms.VectorTransfer.Smov.drawsSafe_ok
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Smulh.drawsSafe_ok
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact Forms.Multiply.Umulh.drawsSafe_ok
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullVector.drawsSafe_ok
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullVector.drawsSafe_ok
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.SmullElement.drawsSafe_ok
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact Forms.VectorArithmetic.UmullElement.drawsSafe_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsScalar.drawsSafe_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqabsVector.drawsSafe_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegScalar.drawsSafe_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqnegVector.drawsSafe_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddScalar.drawsSafe_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqaddVector.drawsSafe_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddScalar.drawsSafe_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqaddVector.drawsSafe_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedScalar.drawsSafe_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalIndexedVector.drawsSafe_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedScalar.drawsSafe_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslIndexedVector.drawsSafe_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalScalar.drawsSafe_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlalVector.drawsSafe_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslScalar.drawsSafe_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmlslVector.drawsSafe_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhScalar.drawsSafe_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhVector.drawsSafe_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhScalar.drawsSafe_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhVector.drawsSafe_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementScalar.drawsSafe_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmulhElementVector.drawsSafe_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementScalar.drawsSafe_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmulhElementVector.drawsSafe_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullScalar.drawsSafe_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullVector.drawsSafe_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedScalar.drawsSafe_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqdmullIndexedVector.drawsSafe_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahScalar.drawsSafe_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahVector.drawsSafe_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshScalar.drawsSafe_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshVector.drawsSafe_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementScalar.drawsSafe_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlahElementVector.drawsSafe_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementScalar.drawsSafe_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrdmlshElementVector.drawsSafe_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlScalar.drawsSafe_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshlVector.drawsSafe_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlScalar.drawsSafe_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlVector.drawsSafe_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlScalar.drawsSafe_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshlVector.drawsSafe_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlScalar.drawsSafe_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshlVector.drawsSafe_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlScalar.drawsSafe_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshlVector.drawsSafe_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlScalar.drawsSafe_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlVector.drawsSafe_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlScalar.drawsSafe_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshlVector.drawsSafe_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshlScalar.drawsSafe_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushl.drawsSafe_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnScalar.drawsSafe_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrnVector.drawsSafe_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnScalar.drawsSafe_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrnVector.drawsSafe_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnScalar.drawsSafe_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqrshrnVector.drawsSafe_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnScalar.drawsSafe_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshrnVector.drawsSafe_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunScalar.drawsSafe_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqrshrunVector.drawsSafe_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunScalar.drawsSafe_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshrunVector.drawsSafe_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateScalar.drawsSafe_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshlImmediateVector.drawsSafe_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateScalar.drawsSafe_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqshluImmediateVector.drawsSafe_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateScalar.drawsSafe_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqshlImmediateVector.drawsSafe_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubScalar.drawsSafe_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqsubVector.drawsSafe_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubScalar.drawsSafe_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqsubVector.drawsSafe_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnScalar.drawsSafe_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtnVector.drawsSafe_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnScalar.drawsSafe_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UqxtnVector.drawsSafe_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunScalar.drawsSafe_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SqxtunVector.drawsSafe_ok
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.SrhaddVector.drawsSafe_ok
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact Forms.VectorArithmetic.UrhaddVector.drawsSafe_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriScalar.drawsSafe_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SriVector.drawsSafe_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrScalar.drawsSafe_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrshrVector.drawsSafe_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraScalar.drawsSafe_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SrsraVector.drawsSafe_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrScalar.drawsSafe_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SshrVector.drawsSafe_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraScalar.drawsSafe_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SsraVector.drawsSafe_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrScalar.drawsSafe_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrshrVector.drawsSafe_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraScalar.drawsSafe_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UrsraVector.drawsSafe_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrScalar.drawsSafe_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UshrVector.drawsSafe_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraScalar.drawsSafe_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsraVector.drawsSafe_ok
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Sshll.drawsSafe_ok
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact Forms.VectorArithmetic.Ushll.drawsSafe_ok
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b, _, h
    => by cases h; exact Forms.LoadStore.St64b.drawsSafe_ok
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv, _, h
    => by cases h; exact Forms.LoadStore.St64bv.drawsSafe_ok
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0, _, h
    => by cases h; exact Forms.LoadStore.St64bv0.drawsSafe_ok
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress, _, h
    => by cases h; exact Forms.SubtractPointer.Subp.drawsSafe_ok
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, _, h
    => by cases h; exact Forms.SubtractPointer.Subps.drawsSafe_ok
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.SudotElement.drawsSafe_ok
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotElement.drawsSafe_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddScalar.drawsSafe_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.SuqaddVector.drawsSafe_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddScalar.drawsSafe_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact Forms.VectorArithmetic.UsqaddVector.drawsSafe_ok
  | svc_aarch64_instrs_system_exceptions_runtime_svc, _, h
    => by cases h; exact Forms.System.Svc.drawsSafe_ok
  | swp_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWP.drawsSafe_ok
  | swpb_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPB.drawsSafe_ok
  | swph_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPH.drawsSafe_ok
  | swpp_aarch64_instrs_memory_atomicops_swp_128, _, h
    => by cases h; exact Forms.LoadStore.Atomic.SWPP.drawsSafe_ok
  | sys_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysl_aarch64_instrs_system_sysops, _, h => nomatch h
  | sysp_aarch64_instrs_system_sysops_128, _, h => nomatch h
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbl.drawsSafe_ok
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact Forms.VectorTransfer.Tbx.drawsSafe_ok
  | tbnz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBNZ.drawsSafe_ok
  | tbz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact Forms.Branch.TBZ.drawsSafe_ok
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn1.drawsSafe_ok
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact Forms.VectorPermute.Trn2.drawsSafe_ok
  | udf_perm_undef_aarch64_instrs_udf, _, h => by cases h; exact Forms.System.Udf.drawsSafe_ok
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg, _, h
    => by cases h; exact Forms.Cssc.Umax.drawsSafe_ok
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg, _, h
    => by cases h; exact Forms.Cssc.Umin.drawsSafe_ok
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, _, h
    => by cases h; exact Forms.VectorTransfer.Umov.drawsSafe_ok
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Urecpe.drawsSafe_ok
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, _, h
    => by cases h; exact Forms.VectorArithmetic.Ursqrte.drawsSafe_ok
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp1.drawsSafe_ok
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact Forms.VectorPermute.Uzp2.drawsSafe_ok
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, h => nomatch h
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, h => nomatch h
  | xaflag_aarch64_instrs_integer_flags_xaflag, _, h
    => by cases h; exact Forms.FlagManipulate.Xaflag.drawsSafe_ok
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, _, h
    => by cases h; exact Forms.Crypto.XAR.drawsSafe_ok
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src, _, h
    => by cases h; exact Forms.IntegerPac.Xpac.drawsSafe_ok
  | xpac_aarch64_instrs_integer_pac_strip_hint, _, h
    => by cases h; exact Forms.System.XpacHint.drawsSafe_ok
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat, _, h
    => by cases h; exact Forms.VectorArithmetic.Xtn.drawsSafe_ok
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip1.drawsSafe_ok
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact Forms.VectorPermute.Zip2.drawsSafe_ok
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Smmla.drawsSafe_ok
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Ummla.drawsSafe_ok
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact Forms.VectorArithmetic.Usmmla.drawsSafe_ok
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, _, h
    => by cases h; exact Forms.VectorArithmetic.UsdotVector.drawsSafe_ok
  | CNTD_R_S__, _, h => by cases h; exact Forms.Sve.Cntd.drawsSafe_ok
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fadd.drawsSafe_ok
  | fdiv_float_aarch64_instrs_float_arithmetic_div, _, h
    => by cases h; exact Forms.ScalarFP.Fdiv.drawsSafe_ok
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fmadd.drawsSafe_ok
  | fmax_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmax.drawsSafe_ok
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmaxnm.drawsSafe_ok
  | fmin_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fmin.drawsSafe_ok
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact Forms.ScalarFP.MinMax.Fminnm.drawsSafe_ok
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fmsub.drawsSafe_ok
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.Fmul.drawsSafe_ok
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmadd.drawsSafe_ok
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmsub.drawsSafe_ok
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact Forms.ScalarFP.NegatedArithmetic.Fnmul.drawsSafe_ok
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary, _, h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact Forms.ScalarFP.Fsub.drawsSafe_ok

end IsaWitness.Forms
end
