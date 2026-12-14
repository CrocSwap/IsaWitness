/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.SeeCleanData
public import IsaWitness.Forms.Table.CensusBranchReady
public import IsaWitness.Forms.Table.CensusWritesMissing11
public import IsaWitness.Forms.Branch.CensusWrites0
public import IsaWitness.Forms.Crypto.CensusWrites0
public import IsaWitness.Forms.LoadStore.CensusWrites0a
public import IsaWitness.Forms.LoadStore.CensusWrites0b
public import IsaWitness.Forms.LoadStore.CensusWrites1a
public import IsaWitness.Forms.LoadStore.CensusWrites1b
public import IsaWitness.Forms.ScalarFP.CensusWrites0a
public import IsaWitness.Forms.ScalarFP.CensusWrites0b
public import IsaWitness.Forms.ScalarFP.CensusWrites1
public import IsaWitness.Forms.SimdStructure.CensusWrites0
public import IsaWitness.Forms.System.CensusWrites0
public import IsaWitness.Forms.Table.CensusWritesSmall0
public import IsaWitness.Forms.Table.CensusWritesSmall1
public import IsaWitness.Forms.VectorArithmetic.CensusWrites0
public import IsaWitness.Forms.VectorArithmetic.CensusWrites1
public import IsaWitness.Forms.VectorLogical.CensusWrites0

/-! Dispatch of census write-footprint + branch `BttOk` facts over `fullData` (D1009). -/

public section
set_option autoImplicit false
namespace IsaWitness.Forms.Table.CensusWrites
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Forms.Impl
open IsaWitness.Forms.Table.SeeCleanData IsaWitness.Forms.Table.CensusBranchReady
open IsaWitness.Forms.System.Missing11

open Form in
theorem fullData_census_writes : ∀ (f : Form) (d : FormData f), fullData f = some d →
    d.AllProgs (·.Writes s3DataLocs) ∨
    (d.AllProgs (·.Writes censusLocs) ∧ d.AllProgs (ProgSetsSat BttOk))
  | abs_aarch64_instrs_integer_arithmetic_unary_abs, _, h
    => by cases h; exact .inl Forms.Cssc.Abs.census_writes_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.AbsScalar.census_writes_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.AbsVector.census_writes_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.NegScalar.census_writes_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.NegVector.census_writes_ok
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact .inl Forms.AddSubCarry.Adc.census_writes_ok
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact .inl Forms.AddSubCarry.Adcs.census_writes_ok
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact .inl Forms.AddSubCarry.Sbc.census_writes_ok
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry, _, h
    => by cases h; exact .inl Forms.AddSubCarry.Sbcs.census_writes_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.AddScalar.census_writes_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.AddVector.census_writes_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SubScalar.census_writes_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SubVector.census_writes_ok
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact .inl Forms.AddSubShift.Add.census_writes_ok
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact .inl Forms.AddSubShift.Adds.census_writes_ok
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact .inl Forms.AddSubShift.Sub.census_writes_ok
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, _, h
    => by cases h; exact .inl Forms.AddSubShift.Subs.census_writes_ok
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact .inl Forms.AddSubImm.Add.census_writes_ok
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact .inl Forms.AddSubImm.Adds.census_writes_ok
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact .inl Forms.AddSubImm.Sub.census_writes_ok
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate, _, h
    => by cases h; exact .inl Forms.AddSubImm.Subs.census_writes_ok
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact .inl Forms.AddSubExtend.Add.census_writes_ok
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact .inl Forms.AddSubExtend.Adds.census_writes_ok
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact .inl Forms.AddSubExtend.Sub.census_writes_ok
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, _, h
    => by cases h; exact .inl Forms.AddSubExtend.Subs.census_writes_ok
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Addhn.census_writes_ok
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Raddhn.census_writes_ok
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Rsubhn.census_writes_ok
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Subhn.census_writes_ok
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.AddpVector.census_writes_ok
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.AddpScalar.census_writes_ok
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Addv.census_writes_ok
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact .inl Forms.AddressRelative.Adr.census_writes_ok
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel, _, h
    => by cases h; exact .inl Forms.AddressRelative.Adrp.census_writes_ok
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact .inl Forms.Crypto.AESD.census_writes_ok
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round, _, h
    => by cases h; exact .inl Forms.Crypto.AESE.census_writes_ok
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact .inl Forms.Crypto.AESIMC.census_writes_ok
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix, _, h
    => by cases h; exact .inl Forms.Crypto.AESMC.census_writes_ok
  | and_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact .inl Forms.LogicalImm.And.census_writes_ok
  | ands_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact .inl Forms.LogicalImm.Ands.census_writes_ok
  | eor_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact .inl Forms.LogicalImm.Eor.census_writes_ok
  | orr_log_imm_aarch64_instrs_integer_logical_immediate, _, h
    => by cases h; exact .inl Forms.LogicalImm.Orr.census_writes_ok
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact .inl Forms.VectorLogical.And.census_writes_ok
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact .inl Forms.VectorLogical.BicReg.census_writes_ok
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact .inl Forms.VectorLogical.Orn.census_writes_ok
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr, _, h
    => by cases h; exact .inl Forms.VectorLogical.OrrReg.census_writes_ok
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact .inl Forms.LogicalShift.And.census_writes_ok
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact .inl Forms.LogicalShift.Ands.census_writes_ok
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact .inl Forms.LogicalShift.Bic.census_writes_ok
  | bics_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact .inl Forms.LogicalShift.Bics.census_writes_ok
  | eon_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact .inl Forms.LogicalShift.Eon.census_writes_ok
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact .inl Forms.LogicalShift.Eor.census_writes_ok
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact .inl Forms.LogicalShift.Orn.census_writes_ok
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg, _, h
    => by cases h; exact .inl Forms.LogicalShift.Orr.census_writes_ok
  | asrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact .inl Forms.VariableShift.Asrv.census_writes_ok
  | lslv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact .inl Forms.VariableShift.Lslv.census_writes_ok
  | lsrv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact .inl Forms.VariableShift.Lsrv.census_writes_ok
  | rorv_aarch64_instrs_integer_shift_variable, _, h
    => by cases h; exact .inl Forms.VariableShift.Rorv.census_writes_ok
  | autda_aarch64_instrs_integer_pac_autda_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Autda.census_writes_ok
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Autdb.census_writes_ok
  | autia_aarch64_instrs_integer_pac_autia_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Autia.census_writes_ok
  | autia_aarch64_instrs_integer_pac_autia_hint, _, h
    => by cases h; exact .inl Forms.System.Autia.census_writes_ok
  | autib_aarch64_instrs_integer_pac_autib_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Autib.census_writes_ok
  | autib_aarch64_instrs_integer_pac_autib_hint, _, h
    => by cases h; exact .inl Forms.System.Autib.census_writes_ok
  | axflag_aarch64_instrs_integer_flags_axflag, _, h
    => by cases h; exact .inl Forms.FlagManipulate.Axflag.census_writes_ok
  | b_uncond_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact .inr ⟨Forms.Branch.B.census_writes_ok, B.btt_ok⟩
  | bl_aarch64_instrs_branch_unconditional_immediate, _, h
    => by cases h; exact .inr ⟨Forms.Branch.BL.census_writes_ok, BL.btt_ok⟩
  | b_cond_aarch64_instrs_branch_conditional_cond, _, h
    => by cases h; exact .inr ⟨Forms.Branch.BCond.census_writes_ok, BCond.btt_ok⟩
  | bc_cond_aarch64_instrs_branch_conditional_hinted, _, h
    => by cases h; exact .inr ⟨Forms.Branch.BCCond.census_writes_ok, BCCond.btt_ok⟩
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax, _, h
    => by cases h; exact .inl Forms.Crypto.BCAX.census_writes_ok
  | bfm_aarch64_instrs_integer_bitfield, _, h
    => by cases h; exact .inl Forms.Bitfield.Bfm.census_writes_ok
  | sbfm_aarch64_instrs_integer_bitfield, _, h
    => by cases h; exact .inl Forms.Bitfield.Sbfm.census_writes_ok
  | ubfm_aarch64_instrs_integer_bitfield, _, h
    => by cases h; exact .inl Forms.Bitfield.Ubfm.census_writes_ok
  | bic_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact .inl Forms.VectorLogical.BicImm.census_writes_ok
  | movi_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact .inl Forms.VectorLogical.Movi.census_writes_ok
  | mvni_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact .inl Forms.VectorLogical.Mvni.census_writes_ok
  | orr_advsimd_imm_aarch64_instrs_vector_logical, _, h
    => by cases h; exact .inl Forms.VectorLogical.OrrImm.census_writes_ok
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact .inl Forms.VectorLogical.Bif.census_writes_ok
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact .inl Forms.VectorLogical.Bit.census_writes_ok
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact .inl Forms.VectorLogical.Bsl.census_writes_ok
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor, _, h
    => by cases h; exact .inl Forms.VectorLogical.Eor.census_writes_ok
  | blr_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact .inr ⟨Forms.Branch.BLR.census_writes_ok, BLR.btt_ok⟩
  | blra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact .inr ⟨Forms.Branch.BLRA.census_writes_ok, BLRA.btt_ok⟩
  | br_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact .inr ⟨Forms.Branch.BR.census_writes_ok, BR.btt_ok⟩
  | bra_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact .inr ⟨Forms.Branch.BRA.census_writes_ok, BRA.btt_ok⟩
  | ret_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact .inr ⟨Forms.Branch.RET.census_writes_ok, RET.btt_ok⟩
  | reta_aarch64_instrs_branch_unconditional_register, _, h
    => by cases h; exact .inr ⟨Forms.Branch.RETA.census_writes_ok, RETA.btt_ok⟩
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint, _, h
    => by cases h; exact .inl Forms.System.Brk.census_writes_ok
  | bti_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inr ⟨Forms.Branch.BTI.census_writes_ok, BTI.btt_ok⟩
  | chkfeat_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Chkfeat.census_writes_ok
  | clrbhb_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Clrbhb.census_writes_ok
  | csdb_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Csdb.census_writes_ok
  | dgh_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Dgh.census_writes_ok
  | esb_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Esb.census_writes_ok
  | gcsb_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inr ⟨Forms.Branch.GCSB.census_writes_ok, GCSB.btt_ok⟩
  | hint_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Hint.census_writes_ok
  | nop_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Nop.census_writes_ok
  | psb_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Psb.census_writes_ok
  | sev_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Sev.census_writes_ok
  | sevl_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Sevl.census_writes_ok
  | tsb_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Tsb.census_writes_ok
  | wfe_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Wfe.census_writes_ok
  | wfi_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Wfi.census_writes_ok
  | yield_aarch64_instrs_system_hints, _, h
    => by cases h; exact .inl Forms.System.Yield.census_writes_ok
  | cas_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.CAS.census_writes_ok
  | casb_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.CASB.census_writes_ok
  | cash_aarch64_instrs_memory_atomicops_cas_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.CASH.census_writes_ok
  | cbnz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact .inr ⟨Forms.Branch.CBNZ.census_writes_ok, CBNZ.btt_ok⟩
  | cbz_aarch64_instrs_branch_conditional_compare, _, h
    => by cases h; exact .inr ⟨Forms.Branch.CBZ.census_writes_ok, CBZ.btt_ok⟩
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact .inl Forms.Conditional.CcmnReg.census_writes_ok
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register, _, h
    => by cases h; exact .inl Forms.Conditional.CcmpReg.census_writes_ok
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact .inl Forms.Conditional.CcmnImm.census_writes_ok
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate, _, h
    => by cases h; exact .inl Forms.Conditional.CcmpImm.census_writes_ok
  | cfinv_aarch64_instrs_integer_flags_cfinv, _, h
    => by cases h; exact .inl Forms.FlagManipulate.Cfinv.census_writes_ok
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Cls.census_writes_ok
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Clz.census_writes_ok
  | cls_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact .inl Forms.LeadingCount.Cls.census_writes_ok
  | clz_int_aarch64_instrs_integer_arithmetic_cnt, _, h
    => by cases h; exact .inl Forms.LeadingCount.Clz.census_writes_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmeqZeroScalar.census_writes_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmeqZero.census_writes_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmgeZeroScalar.census_writes_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmgeZero.census_writes_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmgtZeroScalar.census_writes_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmgtZero.census_writes_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmleZeroScalar.census_writes_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmleZero.census_writes_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmeqRegScalar.census_writes_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmeqReg.census_writes_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmtstScalar.census_writes_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Cmtst.census_writes_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmgeRegScalar.census_writes_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmgeReg.census_writes_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmgtRegScalar.census_writes_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmgtReg.census_writes_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmhiScalar.census_writes_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Cmhi.census_writes_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmhsScalar.census_writes_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Cmhs.census_writes_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmltZeroScalar.census_writes_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.CmltZero.census_writes_ok
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt, _, h
    => by cases h; exact .inl Forms.Cssc.Cnt.census_writes_ok
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Cnt.census_writes_ok
  | crc32_aarch64_instrs_integer_crc, _, h
    => by cases h; exact .inl Forms.Crc.Crc32.census_writes_ok
  | crc32c_aarch64_instrs_integer_crc, _, h
    => by cases h; exact .inl Forms.Crc.Crc32c.census_writes_ok
  | csel_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact .inl Forms.Conditional.Csel.census_writes_ok
  | csinc_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact .inl Forms.Conditional.Csinc.census_writes_ok
  | csinv_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact .inl Forms.Conditional.Csinv.census_writes_ok
  | csneg_aarch64_instrs_integer_conditional_select, _, h
    => by cases h; exact .inl Forms.Conditional.Csneg.census_writes_ok
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz, _, h
    => by cases h; exact .inl Forms.Cssc.Ctz.census_writes_ok
  | dcps1_aarch64_instrs_system_exceptions_debug_exception, _, h
    => by cases h; exact .inl Dcps1.census_writes_ok
  | dcps2_aarch64_instrs_system_exceptions_debug_exception, _, h
    => by cases h; exact .inl Dcps2.census_writes_ok
  | dcps3_aarch64_instrs_system_exceptions_debug_exception, _, h
    => by cases h; exact .inl Dcps3.census_writes_ok
  | dmb_aarch64_instrs_system_barriers_dmb, _, h
    => by cases h; exact .inl Forms.System.Dmb.census_writes_ok
  | drps_aarch64_instrs_branch_unconditional_dret, _, h
    => by cases h; exact .inr ⟨Forms.Branch.DRPS.census_writes_ok, DRPS.btt_ok⟩
  | dsb_aarch64_instrs_system_barriers_dsb, _, h
    => by cases h; exact .inl Forms.System.Dsb.census_writes_ok
  | dsb_aarch64_instrs_system_barriers_dsb_nxs, _, h
    => by cases h; exact .inl Forms.System.DsbNxs.census_writes_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, _, h
    => by cases h; exact .inl Forms.VectorTransfer.DupScalar.census_writes_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, _, h
    => by cases h; exact .inl Forms.VectorTransfer.DupVector.census_writes_ok
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, _, h
    => by cases h; exact .inl Forms.VectorTransfer.DupGeneral.census_writes_ok
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3, _, h
    => by cases h; exact .inl Forms.Crypto.EOR3.census_writes_ok
  | eret_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact .inr ⟨Forms.Branch.ERET.census_writes_ok, ERET.btt_ok⟩
  | ereta_aarch64_instrs_branch_unconditional_eret, _, h
    => by cases h; exact .inr ⟨Forms.Branch.ERETA.census_writes_ok, ERETA.btt_ok⟩
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, _, h
    => by cases h; exact .inl Forms.VectorPermute.Ext.census_writes_ok
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate, _, h
    => by cases h; exact .inl Forms.Extract.Extr.census_writes_ok
  | fabs_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fabs.census_writes_ok
  | fmov_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fmov.census_writes_ok
  | fneg_float_aarch64_instrs_float_arithmetic_unary, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fneg.census_writes_ok
  | fccmp_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fccmp.census_writes_ok
  | fccmpe_float_aarch64_instrs_float_compare_cond, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fccmpe.census_writes_ok
  | fcmp_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcmp.census_writes_ok
  | fcmpe_float_aarch64_instrs_float_compare_uncond, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcmpe.census_writes_ok
  | fcsel_float_aarch64_instrs_float_move_fp_select, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcsel.census_writes_ok
  | fcvt_float_aarch64_instrs_float_convert_fp, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvt.census_writes_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtasHalfScalar.census_writes_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtasFullScalar.census_writes_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtasHalfVector.census_writes_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtasFullVector.census_writes_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtauHalfScalar.census_writes_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtauFullScalar.census_writes_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtauHalfVector.census_writes_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtauFullVector.census_writes_ok
  | fcvtas_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtas.census_writes_ok
  | fcvtau_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtau.census_writes_ok
  | fcvtms_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtms.census_writes_ok
  | fcvtmu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtmu.census_writes_ok
  | fcvtns_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtns.census_writes_ok
  | fcvtnu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtnu.census_writes_ok
  | fcvtps_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtps.census_writes_ok
  | fcvtpu_float_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtpu.census_writes_ok
  | fcvtzs_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtzs.census_writes_ok
  | fcvtzu_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtzu.census_writes_ok
  | fjcvtzs_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fjcvtzs.census_writes_ok
  | fmov_float_gen_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.FmovGen.census_writes_ok
  | scvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Scvtf.census_writes_ok
  | ucvtf_float_int_aarch64_instrs_float_convert_int, _, h
    => by cases h; exact .inl Forms.ScalarFP.Ucvtf.census_writes_ok
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtl.census_writes_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtmsHalfScalar.census_writes_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtmsFullScalar.census_writes_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtmsHalfVector.census_writes_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtmsFullVector.census_writes_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtmuHalfScalar.census_writes_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtmuFullScalar.census_writes_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtmuHalfVector.census_writes_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtmuFullVector.census_writes_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtnsHalfScalar.census_writes_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtnsFullScalar.census_writes_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtnsHalfVector.census_writes_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtnsFullVector.census_writes_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtnuHalfScalar.census_writes_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtnuFullScalar.census_writes_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtnuHalfVector.census_writes_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtnuFullVector.census_writes_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtpsHalfScalar.census_writes_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtpsFullScalar.census_writes_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtpsHalfVector.census_writes_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtpsFullVector.census_writes_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtpuHalfScalar.census_writes_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtpuFullScalar.census_writes_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtpuHalfVector.census_writes_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtpuFullVector.census_writes_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtzsHalfScalar.census_writes_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtzsFullScalar.census_writes_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtzsHalfVector.census_writes_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtzsFullVector.census_writes_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtzuHalfScalar.census_writes_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtzuFullScalar.census_writes_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtzuHalfVector.census_writes_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtzuFullVector.census_writes_ok
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fcvtn.census_writes_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtxnScalar.census_writes_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.FcvtxnVector.census_writes_ok
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact .inl Forms.ScalarFP.ToIntScaled.Fcvtzs.census_writes_ok
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact .inl Forms.ScalarFP.ToIntScaled.Fcvtzu.census_writes_ok
  | scvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact .inl Forms.ScalarFP.FromIntScaled.Scvtf.census_writes_ok
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix, _, h
    => by cases h; exact .inl Forms.ScalarFP.FromIntScaled.Ucvtf.census_writes_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.census_writes_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.census_writes_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.census_writes_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.census_writes_ok
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi, _, h
    => by cases h; exact .inl Forms.VectorLogical.FmovHalfImmediate.census_writes_ok
  | fmov_advsimd_aarch64_instrs_vector_logical, _, h
    => by cases h; exact .inl Forms.VectorLogical.FmovImmediate.census_writes_ok
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm, _, h
    => by cases h; exact .inl Forms.ScalarFP.FmovImm.census_writes_ok
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegralN.Frint32x.census_writes_ok
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegralN.Frint32z.census_writes_ok
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegralN.Frint64x.census_writes_ok
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegralN.Frint64z.census_writes_ok
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.census_writes_ok
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.census_writes_ok
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.census_writes_ok
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.census_writes_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.census_writes_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintAVector.census_writes_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.census_writes_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintIVector.census_writes_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.census_writes_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintMVector.census_writes_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.census_writes_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintNVector.census_writes_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.census_writes_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintPVector.census_writes_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.census_writes_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintXVector.census_writes_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.census_writes_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdRoundIntegral.FrintZVector.census_writes_ok
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegral.FrintA.census_writes_ok
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegral.FrintI.census_writes_ok
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegral.FrintM.census_writes_ok
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegral.FrintN.census_writes_ok
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegral.FrintP.census_writes_ok
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegral.FrintX.census_writes_ok
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint, _, h
    => by cases h; exact .inl Forms.ScalarFP.ScalarRoundIntegral.FrintZ.census_writes_ok
  | hlt_aarch64_instrs_system_exceptions_debug_halt, _, h
    => by cases h; exact .inl Forms.System.Hlt.census_writes_ok
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc, _, h
    => by cases h; exact .inl Forms.System.Hvc.census_writes_ok
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, _, h
    => by cases h; exact .inl Forms.VectorTransfer.InsVector.census_writes_ok
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, _, h
    => by cases h; exact .inl Forms.VectorTransfer.InsGeneral.census_writes_ok
  | isb_aarch64_instrs_system_barriers_isb, _, h
    => by cases h; exact .inl Forms.System.Isb.census_writes_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld1Lane.census_writes_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld1LanePost.census_writes_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld1Replicate.census_writes_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld1ReplicatePost.census_writes_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld2Lane.census_writes_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld2LanePost.census_writes_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld2Replicate.census_writes_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld2ReplicatePost.census_writes_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld3Lane.census_writes_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld3LanePost.census_writes_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld3Replicate.census_writes_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld3ReplicatePost.census_writes_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld4Lane.census_writes_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld4LanePost.census_writes_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld4Replicate.census_writes_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld4ReplicatePost.census_writes_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.St1Lane.census_writes_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.St1LanePost.census_writes_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.St2Lane.census_writes_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.St2LanePost.census_writes_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.St3Lane.census_writes_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.St3LanePost.census_writes_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.St4Lane.census_writes_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.St4LanePost.census_writes_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld1.census_writes_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld1MultiplePost.census_writes_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld2.census_writes_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld2MultiplePost.census_writes_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld3.census_writes_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld3MultiplePost.census_writes_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld4.census_writes_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.Ld4MultiplePost.census_writes_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.St1.census_writes_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.St1MultiplePost.census_writes_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.St2.census_writes_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.St2MultiplePost.census_writes_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.St3.census_writes_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.St3MultiplePost.census_writes_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb, _, h
    => by cases h; exact .inl Forms.SimdStructure.St4.census_writes_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc, _, h
    => by cases h; exact .inl Forms.SimdStructure.St4MultiplePost.census_writes_ok
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc, _, h
    => by cases h; exact .inl Forms.LoadStore.Ld64b.census_writes_ok
  | ldadd_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDADD.census_writes_ok
  | ldaddb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDADDB.census_writes_ok
  | ldaddh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDADDH.census_writes_ok
  | ldclr_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDCLR.census_writes_ok
  | ldclrb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDCLRB.census_writes_ok
  | ldclrh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDCLRH.census_writes_ok
  | ldeor_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDEOR.census_writes_ok
  | ldeorb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDEORB.census_writes_ok
  | ldeorh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDEORH.census_writes_ok
  | ldset_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSET.census_writes_ok
  | ldsetb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSETB.census_writes_ok
  | ldseth_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSETH.census_writes_ok
  | ldsmax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSMAX.census_writes_ok
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSMAXB.census_writes_ok
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSMAXH.census_writes_ok
  | ldsmin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSMIN.census_writes_ok
  | ldsminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSMINB.census_writes_ok
  | ldsminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSMINH.census_writes_ok
  | ldumax_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDUMAX.census_writes_ok
  | ldumaxb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDUMAXB.census_writes_ok
  | ldumaxh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDUMAXH.census_writes_ok
  | ldumin_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDUMIN.census_writes_ok
  | lduminb_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDUMINB.census_writes_ok
  | lduminh_aarch64_instrs_memory_atomicops_ld, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDUMINH.census_writes_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPR.census_writes_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPR_WB.census_writes_ok
  | ldaprb_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPRB.census_writes_ok
  | ldaprh_aarch64_instrs_memory_ordered_rcpc, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPRH.census_writes_ok
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPUR.census_writes_ok
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPURB.census_writes_ok
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPURH.census_writes_ok
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPURSB.census_writes_ok
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPURSH.census_writes_ok
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAPURSW.census_writes_ok
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLUR.census_writes_ok
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLURB.census_writes_ok
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLURH.census_writes_ok
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact .inl Forms.SimdFpOrdered.Ldapur.census_writes_ok
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered, _, h
    => by cases h; exact .inl Forms.SimdFpOrdered.Stlur.census_writes_ok
  | ldar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDAR.census_writes_ok
  | ldarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDARB.census_writes_ok
  | ldarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDARH.census_writes_ok
  | ldlar_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDLAR.census_writes_ok
  | ldlarb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDLARB.census_writes_ok
  | ldlarh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.LDLARH.census_writes_ok
  | stllr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLLR.census_writes_ok
  | stllrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLLRB.census_writes_ok
  | stllrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLLRH.census_writes_ok
  | stlr_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLR.census_writes_ok
  | stlr_aarch64_instrs_memory_ordered_writeback, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLR_WB.census_writes_ok
  | stlrb_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLRB.census_writes_ok
  | stlrh_aarch64_instrs_memory_ordered, _, h
    => by cases h; exact .inl Forms.LoadStore.Ordered.STLRH.census_writes_ok
  | ldaxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.LDAXP.census_writes_ok
  | ldxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.LDXP.census_writes_ok
  | stlxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.STLXP.census_writes_ok
  | stxp_aarch64_instrs_memory_exclusive_pair, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.STXP.census_writes_ok
  | ldaxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.LDAXR.census_writes_ok
  | ldaxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.LDAXRB.census_writes_ok
  | ldaxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.LDAXRH.census_writes_ok
  | ldxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.LDXR.census_writes_ok
  | ldxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.LDXRB.census_writes_ok
  | ldxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.LDXRH.census_writes_ok
  | stlxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.STLXR.census_writes_ok
  | stlxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.STLXRB.census_writes_ok
  | stlxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.STLXRH.census_writes_ok
  | stxr_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.STXR.census_writes_ok
  | stxrb_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.STXRB.census_writes_ok
  | stxrh_aarch64_instrs_memory_exclusive_single, _, h
    => by cases h; exact .inl Forms.LoadStore.Exclusive.STXRH.census_writes_ok
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDCLRP.census_writes_ok
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldnp.census_writes_ok
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc, _, h
    => by cases h; exact .inl Forms.LoadStore.Stnp.census_writes_ok
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact .inl Forms.SimdFpPair.Ldnp.census_writes_ok
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc, _, h
    => by cases h; exact .inl Forms.SimdFpPair.Stnp.census_writes_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact .inl Forms.SimdFpPair.LdpPost.census_writes_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact .inl Forms.SimdFpPair.LdpPre.census_writes_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact .inl Forms.SimdFpPair.LdpOffset.census_writes_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx, _, h
    => by cases h; exact .inl Forms.SimdFpPair.StpPost.census_writes_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx, _, h
    => by cases h; exact .inl Forms.SimdFpPair.StpPre.census_writes_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset, _, h
    => by cases h; exact .inl Forms.SimdFpPair.StpOffset.census_writes_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdpPost.census_writes_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdpPre.census_writes_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact .inl Forms.LoadStore.LdpOffset.census_writes_ok
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdpswPost.census_writes_ok
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdpswPre.census_writes_ok
  | ldpsw_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact .inl Forms.LoadStore.LdpswOffset.census_writes_ok
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.StpPost.census_writes_ok
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.StpPre.census_writes_ok
  | stp_gen_aarch64_instrs_memory_pair_general_offset, _, h
    => by cases h; exact .inl Forms.LoadStore.StpOffset.census_writes_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.SimdFpImmediate.LdrPost.census_writes_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.SimdFpImmediate.LdrPre.census_writes_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.SimdFpUnsigned.Ldr.census_writes_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.SimdFpImmediate.StrPost.census_writes_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.SimdFpImmediate.StrPre.census_writes_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.SimdFpUnsigned.Str.census_writes_ok
  | ldr_lit_gen_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrLit.census_writes_ok
  | ldrsw_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrswLit.census_writes_ok
  | prfm_lit_aarch64_instrs_memory_literal_general, _, h
    => by cases h; exact .inl Forms.LoadStore.PrfmLit.census_writes_ok
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp, _, h
    => by cases h; exact .inl Forms.SimdFpLiteral.census_writes_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrImmPost.census_writes_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrImmPre.census_writes_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrImmU.census_writes_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrbImmPost.census_writes_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrbImmPre.census_writes_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrbImmU.census_writes_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrhImmPost.census_writes_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrhImmPre.census_writes_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrhImmU.census_writes_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrsbImmPost.census_writes_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrsbImmPre.census_writes_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrsbImmU.census_writes_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrshImmPost.census_writes_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrshImmPre.census_writes_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrshImmU.census_writes_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrswImmPost.census_writes_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrswImmPre.census_writes_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrswImmU.census_writes_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.StrImmPost.census_writes_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.StrImmPre.census_writes_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.StrImmU.census_writes_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.StrbImmPost.census_writes_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.StrbImmPre.census_writes_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.StrbImmU.census_writes_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.StrhImmPost.census_writes_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx, _, h
    => by cases h; exact .inl Forms.LoadStore.StrhImmPre.census_writes_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.StrhImmU.census_writes_ok
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrReg.census_writes_ok
  | ldrb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrbReg.census_writes_ok
  | ldrh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrhReg.census_writes_ok
  | ldrsb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrsbReg.census_writes_ok
  | ldrsh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrshReg.census_writes_ok
  | ldrsw_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.LdrswReg.census_writes_ok
  | prfm_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.PrfmReg.census_writes_ok
  | str_reg_gen_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.StrReg.census_writes_ok
  | strb_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.StrbReg.census_writes_ok
  | strh_reg_aarch64_instrs_memory_single_general_register, _, h
    => by cases h; exact .inl Forms.LoadStore.StrhReg.census_writes_ok
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact .inl Forms.SimdFpRegister.Ldr.census_writes_ok
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register, _, h
    => by cases h; exact .inl Forms.SimdFpRegister.Str.census_writes_ok
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldra.census_writes_ok
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.LDSETP.census_writes_ok
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldtr.census_writes_ok
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldtrb.census_writes_ok
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldtrh.census_writes_ok
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldtrsb.census_writes_ok
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldtrsh.census_writes_ok
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldtrsw.census_writes_ok
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Sttr.census_writes_ok
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Sttrb.census_writes_ok
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv, _, h
    => by cases h; exact .inl Forms.LoadStore.Sttrh.census_writes_ok
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.SimdFpImmediate.Ldur.census_writes_ok
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.SimdFpImmediate.Stur.census_writes_ok
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldur.census_writes_ok
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldurb.census_writes_ok
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldurh.census_writes_ok
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldursb.census_writes_ok
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldursh.census_writes_ok
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Ldursw.census_writes_ok
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Prfum.census_writes_ok
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Stur.census_writes_ok
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Sturb.census_writes_ok
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal, _, h
    => by cases h; exact .inl Forms.LoadStore.Sturh.census_writes_ok
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact .inl Forms.Multiply.Madd.census_writes_ok
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub, _, h
    => by cases h; exact .inl Forms.Multiply.Msub.census_writes_ok
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.MlaVector.census_writes_ok
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.MlsVector.census_writes_ok
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.MlaElement.census_writes_ok
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.MlsElement.census_writes_ok
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact .inl Forms.MoveWide.Movk.census_writes_ok
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact .inl Forms.MoveWide.Movn.census_writes_ok
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide, _, h
    => by cases h; exact .inl Forms.MoveWide.Movz.census_writes_ok
  | mrs_aarch64_instrs_system_register_system, _, h
    => by cases h; exact .inl Mrs.census_writes_ok
  | msr_reg_aarch64_instrs_system_register_system, _, h
    => by cases h; exact .inl Msr.census_writes_ok
  | msr_imm_aarch64_instrs_system_register_cpsr, _, h
    => by cases h; exact .inl MsrImmediate.census_writes_ok
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.MulVector.census_writes_ok
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.PmulVector.census_writes_ok
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.MulElement.census_writes_ok
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, _, h
    => by cases h; exact .inl Forms.VectorLogical.Not.census_writes_ok
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Pacda.census_writes_ok
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Pacdb.census_writes_ok
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Pacga.census_writes_ok
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Pacia.census_writes_ok
  | pacia_aarch64_instrs_integer_pac_pacia_hint, _, h
    => by cases h; exact .inl Forms.System.PaciaHint.census_writes_ok
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Pacib.census_writes_ok
  | pacib_aarch64_instrs_integer_pac_pacib_hint, _, h
    => by cases h; exact .inl Forms.System.PacibHint.census_writes_ok
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly, _, h
    => by cases h; exact .inl Forms.Crypto.PMULL.census_writes_ok
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned, _, h
    => by cases h; exact .inl Forms.LoadStore.PrfmImm.census_writes_ok
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1, _, h
    => by cases h; exact .inl Forms.Crypto.RAX1.census_writes_ok
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Rbit.census_writes_ok
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit, _, h
    => by cases h; exact .inl Forms.Reversal.Rbit.census_writes_ok
  | rev_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact .inl Forms.Reversal.Rev.census_writes_ok
  | rev16_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact .inl Forms.Reversal.Rev16.census_writes_ok
  | rev32_int_aarch64_instrs_integer_arithmetic_rev, _, h
    => by cases h; exact .inl Forms.Reversal.Rev32.census_writes_ok
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Rev16.census_writes_ok
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Rev32.census_writes_ok
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Rev64.census_writes_ok
  | rmif_aarch64_instrs_integer_flags_rmif, _, h
    => by cases h; exact .inl Forms.FlagManipulate.Rmif.census_writes_ok
  | rprfm_reg_aarch64_instrs_memory_single_general_range, _, h
    => by cases h; exact .inl Forms.LoadStore.Rprfm.census_writes_ok
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Rshrn.census_writes_ok
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Shrn.census_writes_ok
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SabaVector.census_writes_ok
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SabdVector.census_writes_ok
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UabaVector.census_writes_ok
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UabdVector.census_writes_ok
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SabalVector.census_writes_ok
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SabdlVector.census_writes_ok
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UabalVector.census_writes_ok
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UabdlVector.census_writes_ok
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Sadalp.census_writes_ok
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Saddlp.census_writes_ok
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Uadalp.census_writes_ok
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Uaddlp.census_writes_ok
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Saddl.census_writes_ok
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Ssubl.census_writes_ok
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Uaddl.census_writes_ok
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Usubl.census_writes_ok
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Saddlv.census_writes_ok
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Uaddlv.census_writes_ok
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Saddw.census_writes_ok
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Ssubw.census_writes_ok
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Uaddw.census_writes_ok
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Usubw.census_writes_ok
  | sb_aarch64_instrs_system_barriers_sb, _, h
    => by cases h; exact .inl Forms.System.Sb.census_writes_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.census_writes_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.census_writes_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.census_writes_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.census_writes_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.census_writes_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.census_writes_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.census_writes_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.census_writes_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.census_writes_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.census_writes_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.census_writes_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd, _, h
    => by cases h; exact .inl Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.census_writes_ok
  | sdiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact .inl Forms.Divide.Sdiv.census_writes_ok
  | udiv_aarch64_instrs_integer_arithmetic_div, _, h
    => by cases h; exact .inl Forms.Divide.Udiv.census_writes_ok
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SdotVector.census_writes_ok
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UdotVector.census_writes_ok
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SdotElement.census_writes_ok
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UdotElement.census_writes_ok
  | setf_aarch64_instrs_integer_flags_setf, _, h
    => by cases h; exact .inl Forms.FlagManipulate.Setf.census_writes_ok
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose, _, h
    => by cases h; exact .inl Forms.Crypto.SHA1C.census_writes_ok
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash, _, h
    => by cases h; exact .inl Forms.Crypto.SHA1H.census_writes_ok
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority, _, h
    => by cases h; exact .inl Forms.Crypto.SHA1M.census_writes_ok
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity, _, h
    => by cases h; exact .inl Forms.Crypto.SHA1P.census_writes_ok
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0, _, h
    => by cases h; exact .inl Forms.Crypto.SHA1SU0.census_writes_ok
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1, _, h
    => by cases h; exact .inl Forms.Crypto.SHA1SU1.census_writes_ok
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact .inl Forms.Crypto.SHA256H.census_writes_ok
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash, _, h
    => by cases h; exact .inl Forms.Crypto.SHA256H2.census_writes_ok
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0, _, h
    => by cases h; exact .inl Forms.Crypto.SHA256SU0.census_writes_ok
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1, _, h
    => by cases h; exact .inl Forms.Crypto.SHA256SU1.census_writes_ok
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h, _, h
    => by cases h; exact .inl Forms.Crypto.SHA512H.census_writes_ok
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2, _, h
    => by cases h; exact .inl Forms.Crypto.SHA512H2.census_writes_ok
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0, _, h
    => by cases h; exact .inl Forms.Crypto.SHA512SU0.census_writes_ok
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1, _, h
    => by cases h; exact .inl Forms.Crypto.SHA512SU1.census_writes_ok
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.ShaddVector.census_writes_ok
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UhaddVector.census_writes_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.ShlScalar.census_writes_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.ShlVector.census_writes_ok
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Shll.census_writes_ok
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.ShsubVector.census_writes_ok
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UhsubVector.census_writes_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SliScalar.census_writes_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SliVector.census_writes_ok
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1, _, h
    => by cases h; exact .inl Forms.Crypto.SM3PARTW1.census_writes_ok
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2, _, h
    => by cases h; exact .inl Forms.Crypto.SM3PARTW2.census_writes_ok
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1, _, h
    => by cases h; exact .inl Forms.Crypto.SM3SS1.census_writes_ok
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a, _, h
    => by cases h; exact .inl Forms.Crypto.SM3TT1A.census_writes_ok
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b, _, h
    => by cases h; exact .inl Forms.Crypto.SM3TT1B.census_writes_ok
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a, _, h
    => by cases h; exact .inl Forms.Crypto.SM3TT2A.census_writes_ok
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b, _, h
    => by cases h; exact .inl Forms.Crypto.SM3TT2B.census_writes_ok
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc, _, h
    => by cases h; exact .inl Forms.Crypto.SM4E.census_writes_ok
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey, _, h
    => by cases h; exact .inl Forms.Crypto.SM4EKEY.census_writes_ok
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact .inl Forms.Multiply.Smaddl.census_writes_ok
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact .inl Forms.MultiplySubLong.Smsubl.census_writes_ok
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact .inl Forms.Multiply.Umaddl.census_writes_ok
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64, _, h
    => by cases h; exact .inl Forms.MultiplySubLong.Umsubl.census_writes_ok
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg, _, h
    => by cases h; exact .inl Forms.Cssc.Smax.census_writes_ok
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SmaxVector.census_writes_ok
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SminVector.census_writes_ok
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UmaxVector.census_writes_ok
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UminVector.census_writes_ok
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Smaxp.census_writes_ok
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Sminp.census_writes_ok
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Umaxp.census_writes_ok
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Uminp.census_writes_ok
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Smaxv.census_writes_ok
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Sminv.census_writes_ok
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Umaxv.census_writes_ok
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Uminv.census_writes_ok
  | smc_aarch64_instrs_system_exceptions_runtime_smc, _, h
    => by cases h; exact .inl Forms.System.Smc.census_writes_ok
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg, _, h
    => by cases h; exact .inl Forms.Cssc.Smin.census_writes_ok
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SmlalVector.census_writes_ok
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SmlslVector.census_writes_ok
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UmlalVector.census_writes_ok
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UmlslVector.census_writes_ok
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SmlalElement.census_writes_ok
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SmlslElement.census_writes_ok
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UmlalElement.census_writes_ok
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UmlslElement.census_writes_ok
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, _, h
    => by cases h; exact .inl Forms.VectorTransfer.Smov.census_writes_ok
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact .inl Forms.Multiply.Smulh.census_writes_ok
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi, _, h
    => by cases h; exact .inl Forms.Multiply.Umulh.census_writes_ok
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SmullVector.census_writes_ok
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UmullVector.census_writes_ok
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SmullElement.census_writes_ok
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UmullElement.census_writes_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqabsScalar.census_writes_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqabsVector.census_writes_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqnegScalar.census_writes_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqnegVector.census_writes_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqaddScalar.census_writes_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqaddVector.census_writes_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqaddScalar.census_writes_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqaddVector.census_writes_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmlalIndexedScalar.census_writes_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmlalIndexedVector.census_writes_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmlslIndexedScalar.census_writes_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmlslIndexedVector.census_writes_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmlalScalar.census_writes_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmlalVector.census_writes_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmlslScalar.census_writes_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmlslVector.census_writes_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmulhScalar.census_writes_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmulhVector.census_writes_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmulhScalar.census_writes_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmulhVector.census_writes_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmulhElementScalar.census_writes_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmulhElementVector.census_writes_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmulhElementScalar.census_writes_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmulhElementVector.census_writes_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmullScalar.census_writes_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmullVector.census_writes_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmullIndexedScalar.census_writes_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqdmullIndexedVector.census_writes_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmlahScalar.census_writes_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmlahVector.census_writes_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      , _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmlshScalar.census_writes_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      , _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmlshVector.census_writes_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmlahElementScalar.census_writes_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmlahElementVector.census_writes_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmlshElementScalar.census_writes_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrdmlshElementVector.census_writes_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrshlScalar.census_writes_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrshlVector.census_writes_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshlScalar.census_writes_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshlVector.census_writes_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SrshlScalar.census_writes_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SrshlVector.census_writes_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SshlScalar.census_writes_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SshlVector.census_writes_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqrshlScalar.census_writes_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqrshlVector.census_writes_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqshlScalar.census_writes_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqshlVector.census_writes_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UrshlScalar.census_writes_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UrshlVector.census_writes_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UshlScalar.census_writes_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Ushl.census_writes_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrshrnScalar.census_writes_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrshrnVector.census_writes_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshrnScalar.census_writes_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshrnVector.census_writes_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqrshrnScalar.census_writes_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqrshrnVector.census_writes_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqshrnScalar.census_writes_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqshrnVector.census_writes_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrshrunScalar.census_writes_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqrshrunVector.census_writes_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshrunScalar.census_writes_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshrunVector.census_writes_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshlImmediateScalar.census_writes_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshlImmediateVector.census_writes_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshluImmediateScalar.census_writes_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqshluImmediateVector.census_writes_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqshlImmediateScalar.census_writes_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqshlImmediateVector.census_writes_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqsubScalar.census_writes_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqsubVector.census_writes_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqsubScalar.census_writes_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqsubVector.census_writes_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqxtnScalar.census_writes_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqxtnVector.census_writes_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqxtnScalar.census_writes_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UqxtnVector.census_writes_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqxtunScalar.census_writes_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SqxtunVector.census_writes_ok
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SrhaddVector.census_writes_ok
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UrhaddVector.census_writes_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SriScalar.census_writes_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SriVector.census_writes_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SrshrScalar.census_writes_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SrshrVector.census_writes_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SrsraScalar.census_writes_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SrsraVector.census_writes_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SshrScalar.census_writes_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SshrVector.census_writes_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SsraScalar.census_writes_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SsraVector.census_writes_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UrshrScalar.census_writes_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UrshrVector.census_writes_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UrsraScalar.census_writes_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UrsraVector.census_writes_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UshrScalar.census_writes_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UshrVector.census_writes_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UsraScalar.census_writes_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UsraVector.census_writes_ok
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Sshll.census_writes_ok
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Ushll.census_writes_ok
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b, _, h
    => by cases h; exact .inl Forms.LoadStore.St64b.census_writes_ok
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv, _, h
    => by cases h; exact .inl Forms.LoadStore.St64bv.census_writes_ok
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0, _, h
    => by cases h; exact .inl Forms.LoadStore.St64bv0.census_writes_ok
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress, _, h
    => by cases h; exact .inl Forms.SubtractPointer.Subp.census_writes_ok
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags, _, h
    => by cases h; exact .inl Forms.SubtractPointer.Subps.census_writes_ok
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SudotElement.census_writes_ok
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UsdotElement.census_writes_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SuqaddScalar.census_writes_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.SuqaddVector.census_writes_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UsqaddScalar.census_writes_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UsqaddVector.census_writes_ok
  | svc_aarch64_instrs_system_exceptions_runtime_svc, _, h
    => by cases h; exact .inl Forms.System.Svc.census_writes_ok
  | swp_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.SWP.census_writes_ok
  | swpb_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.SWPB.census_writes_ok
  | swph_aarch64_instrs_memory_atomicops_swp, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.SWPH.census_writes_ok
  | swpp_aarch64_instrs_memory_atomicops_swp_128, _, h
    => by cases h; exact .inl Forms.LoadStore.Atomic.SWPP.census_writes_ok
  | sys_aarch64_instrs_system_sysops, _, h
    => by cases h; exact .inl Sys.census_writes_ok
  | sysl_aarch64_instrs_system_sysops, _, h
    => by cases h; exact .inl Sysl.census_writes_ok
  | sysp_aarch64_instrs_system_sysops_128, _, h
    => by cases h; exact .inl Sysp.census_writes_ok
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact .inl Forms.VectorTransfer.Tbl.census_writes_ok
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, _, h
    => by cases h; exact .inl Forms.VectorTransfer.Tbx.census_writes_ok
  | tbnz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact .inr ⟨Forms.Branch.TBNZ.census_writes_ok, TBNZ.btt_ok⟩
  | tbz_aarch64_instrs_branch_conditional_test, _, h
    => by cases h; exact .inr ⟨Forms.Branch.TBZ.census_writes_ok, TBZ.btt_ok⟩
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact .inl Forms.VectorPermute.Trn1.census_writes_ok
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose, _, h
    => by cases h; exact .inl Forms.VectorPermute.Trn2.census_writes_ok
  | udf_perm_undef_aarch64_instrs_udf, _, h
    => by cases h; exact .inl Forms.System.Udf.census_writes_ok
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg, _, h
    => by cases h; exact .inl Forms.Cssc.Umax.census_writes_ok
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg, _, h
    => by cases h; exact .inl Forms.Cssc.Umin.census_writes_ok
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, _, h
    => by cases h; exact .inl Forms.VectorTransfer.Umov.census_writes_ok
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Urecpe.census_writes_ok
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Ursqrte.census_writes_ok
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact .inl Forms.VectorPermute.Uzp1.census_writes_ok
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip, _, h
    => by cases h; exact .inl Forms.VectorPermute.Uzp2.census_writes_ok
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, h
    => by cases h; exact .inl Wfet.census_writes_ok
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, h
    => by cases h; exact .inl Wfit.census_writes_ok
  | xaflag_aarch64_instrs_integer_flags_xaflag, _, h
    => by cases h; exact .inl Forms.FlagManipulate.Xaflag.census_writes_ok
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar, _, h
    => by cases h; exact .inl Forms.Crypto.XAR.census_writes_ok
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src, _, h
    => by cases h; exact .inl Forms.IntegerPac.Xpac.census_writes_ok
  | xpac_aarch64_instrs_integer_pac_strip_hint, _, h
    => by cases h; exact .inl Forms.System.XpacHint.census_writes_ok
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Xtn.census_writes_ok
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact .inl Forms.VectorPermute.Zip1.census_writes_ok
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip, _, h
    => by cases h; exact .inl Forms.VectorPermute.Zip2.census_writes_ok
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Smmla.census_writes_ok
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Ummla.census_writes_ok
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.Usmmla.census_writes_ok
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot, _, h
    => by cases h; exact .inl Forms.VectorArithmetic.UsdotVector.census_writes_ok
  | CNTD_R_S__, _, h => by cases h; exact .inl Forms.Sve.Cntd.census_writes_ok
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fadd.census_writes_ok
  | fdiv_float_aarch64_instrs_float_arithmetic_div, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fdiv.census_writes_ok
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fmadd.census_writes_ok
  | fmax_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact .inl Forms.ScalarFP.MinMax.Fmax.census_writes_ok
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact .inl Forms.ScalarFP.MinMax.Fmaxnm.census_writes_ok
  | fmin_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact .inl Forms.ScalarFP.MinMax.Fmin.census_writes_ok
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min, _, h
    => by cases h; exact .inl Forms.ScalarFP.MinMax.Fminnm.census_writes_ok
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact .inl Forms.ScalarFP.NegatedArithmetic.Fmsub.census_writes_ok
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fmul.census_writes_ok
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact .inl Forms.ScalarFP.NegatedArithmetic.Fnmadd.census_writes_ok
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub, _, h
    => by cases h; exact .inl Forms.ScalarFP.NegatedArithmetic.Fnmsub.census_writes_ok
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product, _, h
    => by cases h; exact .inl Forms.ScalarFP.NegatedArithmetic.Fnmul.census_writes_ok
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary, _, h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub, _, h
    => by cases h; exact .inl Forms.ScalarFP.Fsub.census_writes_ok


end IsaWitness.Forms.Table.CensusWrites
end
