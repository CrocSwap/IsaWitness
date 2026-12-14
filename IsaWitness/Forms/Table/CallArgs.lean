module
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Forms.Table.Calls
public import IsaWitness.Forms.Kit.CallArgs.Rules
public import IsaWitness.Cycle.Interface.S3.CensusDefs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.MemCallAcc
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.Forms.CallArgs.SimdMem
public import IsaWitness.Forms.CallArgs.LoadStore0
public import IsaWitness.Forms.CallArgs.LoadStore1
public import IsaWitness.Forms.CallArgs.LoadStore2
public import IsaWitness.Forms.CallArgs.LoadStore3
public import IsaWitness.Forms.CallArgs.LoadStore4
public import IsaWitness.Forms.CallArgs.LoadStore5
public import IsaWitness.Forms.CallArgs.ScalarFP0
public import IsaWitness.Forms.CallArgs.ScalarFP1
public import IsaWitness.Forms.CallArgs.VectorArith0
public import IsaWitness.Forms.CallArgs.VectorArith1
public import IsaWitness.Forms.CallArgs.VectorArith2
public import IsaWitness.Forms.CallArgs.BranchSysSve
public import IsaWitness.Forms.CallArgs.MiscVec

/-!
# IsaWitness.Forms.Table.CallArgs: `callArgs_ok` dispatch over `Export.data` (D906 cheap shape)

Dispatches `callArgs_ok` at `Q := @CensusEncQV2` for all 774 forms in `Export.data`:
- 100 unconditional-call forms via generic `callArgs_of_calls` over `Export.calls_ok`,
- 674 remaining forms via 14 consolidated `IsaWitness.Forms.CallArgs.*` modules.
-/

public section
set_option autoImplicit false
namespace IsaWitness.Forms.Export
open IsaWitness.Std IsaWitness.Std.Form IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Kit.CallArgs.Rules

private def isUncondKind : CallKind → Bool
  | .callSupervisor | .softwareBreakpoint | .spAlignmentFault | .branchTargetException
  | .undefinedFault | .checkSupervisorTrap | .barrier | .barrierExt | .pac
  | .defect _ => true
  | _ => false

private theorem cq_of_uncond (s : State) {α : Type} (c : Call α)
    (h : isUncondKind c.kind = true) : CensusEncQV2 s c := by
  cases c with
  | mem m => cases m <;> cases h
  | exc e =>
    cases e with
    | callSupervisor _ => exact cq_svc s _
    | softwareBreakpoint _ => exact cq_brk s _
    | spAlignmentFault => exact cq_spAlign s
    | branchTargetException _ => exact cq_bte s _
    | undefinedFault => exact cq_undef s
    | checkSupervisorTrap _ => exact cq_checkSvc s _
    | systemAccessTrap _ _ | fpAccessTrap _ | takeException _ _ _ _ | alignmentAbort _ _ =>
      cases h
  | barrier _ => exact cq_barrier s _
  | barrierExt _ => exact cq_barrierExt s _
  | sys op => cases op <;> cases h
  | userSys op => cases op <;> cases h
  | profile _ => cases h
  | debug _ => cases h
  | failDsbTransaction => cases h
  | pac _ => exact cq_pac s _
  | query _ => cases h
  | defect _ => exact cq_defect s _

private theorem callArgs_of_calls_local {f : Form} (d : FormData f)
    (hc : d.AllProgs (·.Calls d.calls)) (hu : d.calls.all isUncondKind = true) :
    d.AllProgs (·.CallArgs @CensusEncQV2 (fun _ => True)) := by
  have hmem : ∀ k ∈ d.calls, isUncondKind k = true := fun k hk => List.all_eq_true.mp hu k hk
  have aux : ∀ {p : Prog} (G : IsaWitness.ModelIface.Model.Regs → Prop),
      p.Calls d.calls → p.CallArgs @CensusEncQV2 G := by
    intro p G h
    induction h generalizing G with
    | done => exact trivial
    | setRegs _ ih => exact ih _
    | bump _ ih => exact ih _
    | skip _ ih => exact ih _
    | peek _ ih => exact fun v => ih v _
    | choose _ ih => exact fun v => ih v _
    | test _ _ iht ihe => exact ⟨iht _, ihe _⟩
    | call hck _ ih =>
      exact ⟨fun s _ => cq_of_uncond s _ (hmem _ (hck s)), fun v => ih v _⟩
    | raise => exact trivial
  exact fun cs hcs real _ x => aux (fun _ => True) (hc cs hcs real x)

theorem callArgs_ok
    [IsaWitness.ModelIface.ModelFacts.MemCallAcc.Facts]
    [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
    [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts] :
    ∀ (f : Form) (d : FormData f), IsaWitness.Forms.Export.data f = some d →
      d.AllProgs (·.CallArgs @CensusEncQV2 (fun _ => True))

  | abs_aarch64_instrs_integer_arithmetic_unary_abs => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.AbsScalar.callArgs_ok
  | abs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.AbsVector.callArgs_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.NegScalar.callArgs_ok
  | neg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.NegVector.callArgs_ok
  | adc_aarch64_instrs_integer_arithmetic_add_sub_carry => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | adcs_aarch64_instrs_integer_arithmetic_add_sub_carry => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sbc_aarch64_instrs_integer_arithmetic_add_sub_carry => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sbcs_aarch64_instrs_integer_arithmetic_add_sub_carry => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.AddScalar.callArgs_ok
  | add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.AddVector.callArgs_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SubScalar.callArgs_ok
  | sub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SubVector.callArgs_ok
  | add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | adds_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sub_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | subs_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | adds_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sub_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | subs_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | adds_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | subs_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | addhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Addhn.callArgs_ok
  | raddhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Raddhn.callArgs_ok
  | rsubhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rsubhn.callArgs_ok
  | subhn_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_narrow => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Subhn.callArgs_ok
  | addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.AddpVector.callArgs_ok
  | addp_advsimd_pair_aarch64_instrs_vector_reduce_add_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.AddpScalar.callArgs_ok
  | addv_advsimd_aarch64_instrs_vector_reduce_add_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Addv.callArgs_ok
  | adr_aarch64_instrs_integer_arithmetic_address_pc_rel => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | adrp_aarch64_instrs_integer_arithmetic_address_pc_rel => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | aesd_advsimd_aarch64_instrs_vector_crypto_aes_round => fun _ h => by
    cases h; exact Impl.Forms.Crypto.AESD.callArgs_ok
  | aese_advsimd_aarch64_instrs_vector_crypto_aes_round => fun _ h => by
    cases h; exact Impl.Forms.Crypto.AESE.callArgs_ok
  | aesimc_advsimd_aarch64_instrs_vector_crypto_aes_mix => fun _ h => by
    cases h; exact Impl.Forms.Crypto.AESIMC.callArgs_ok
  | aesmc_advsimd_aarch64_instrs_vector_crypto_aes_mix => fun _ h => by
    cases h; exact Impl.Forms.Crypto.AESMC.callArgs_ok
  | and_log_imm_aarch64_instrs_integer_logical_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ands_log_imm_aarch64_instrs_integer_logical_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | eor_log_imm_aarch64_instrs_integer_logical_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | orr_log_imm_aarch64_instrs_integer_logical_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | and_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.And.callArgs_ok
  | bic_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.BicReg.callArgs_ok
  | orn_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Orn.callArgs_ok
  | orr_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_logical_and_orr => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.OrrReg.callArgs_ok
  | and_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ands_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | bic_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | bics_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | eon_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | eor_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | orn_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | orr_log_shift_aarch64_instrs_integer_logical_shiftedreg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | asrv_aarch64_instrs_integer_shift_variable => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | lslv_aarch64_instrs_integer_shift_variable => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | lsrv_aarch64_instrs_integer_shift_variable => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | rorv_aarch64_instrs_integer_shift_variable => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | autda_aarch64_instrs_integer_pac_autda_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Autda.callArgs_ok
  | autdb_aarch64_instrs_integer_pac_autdb_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Autdb.callArgs_ok
  | autia_aarch64_instrs_integer_pac_autia_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Autia.callArgs_ok
  | autia_aarch64_instrs_integer_pac_autia_hint => fun _ h => by
    cases h; exact Impl.Forms.System.Autia.callArgs_ok
  | autib_aarch64_instrs_integer_pac_autib_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Autib.callArgs_ok
  | autib_aarch64_instrs_integer_pac_autib_hint => fun _ h => by
    cases h; exact Impl.Forms.System.Autib.callArgs_ok
  | axflag_aarch64_instrs_integer_flags_axflag => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | b_uncond_aarch64_instrs_branch_unconditional_immediate => fun _ h => by
    cases h; exact Impl.Forms.Branch.B.callArgs_ok
  | bl_aarch64_instrs_branch_unconditional_immediate => fun _ h => by
    cases h; exact Impl.Forms.Branch.BL.callArgs_ok
  | b_cond_aarch64_instrs_branch_conditional_cond => fun _ h => by
    cases h; exact Impl.Forms.Branch.BCond.callArgs_ok
  | bc_cond_aarch64_instrs_branch_conditional_hinted => fun _ h => by
    cases h; exact Impl.Forms.Branch.BCCond.callArgs_ok
  | bcax_advsimd_aarch64_instrs_vector_crypto_sha3_bcax => fun _ h => by
    cases h; exact Impl.Forms.Crypto.BCAX.callArgs_ok
  | bfm_aarch64_instrs_integer_bitfield => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sbfm_aarch64_instrs_integer_bitfield => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ubfm_aarch64_instrs_integer_bitfield => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | bic_advsimd_imm_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.BicImm.callArgs_ok
  | movi_advsimd_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Movi.callArgs_ok
  | mvni_advsimd_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Mvni.callArgs_ok
  | orr_advsimd_imm_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.OrrImm.callArgs_ok
  | bif_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Bif.callArgs_ok
  | bit_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Bit.callArgs_ok
  | bsl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Bsl.callArgs_ok
  | eor_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_logical_bsl_eor => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Eor.callArgs_ok
  | blr_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.BLR.callArgs_ok
  | blra_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.BLRA.callArgs_ok
  | br_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.BR.callArgs_ok
  | bra_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.BRA.callArgs_ok
  | ret_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.RET.callArgs_ok
  | reta_aarch64_instrs_branch_unconditional_register => fun _ h => by
    cases h; exact Impl.Forms.Branch.RETA.callArgs_ok
  | brk_aarch64_instrs_system_exceptions_debug_breakpoint => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | bti_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | chkfeat_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Chkfeat.callArgs_ok
  | clrbhb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | csdb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Csdb.callArgs_ok
  | dgh_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | esb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Esb.callArgs_ok
  | gcsb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | hint_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Hint.callArgs_ok
  | nop_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | psb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sev_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sevl_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Sevl.callArgs_ok
  | tsb_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | wfe_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Wfe.callArgs_ok
  | wfi_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact Impl.Forms.System.Wfi.callArgs_ok
  | yield_aarch64_instrs_system_hints => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | cas_aarch64_instrs_memory_atomicops_cas_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.CAS.callArgs_ok
  | casb_aarch64_instrs_memory_atomicops_cas_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.CASB.callArgs_ok
  | cash_aarch64_instrs_memory_atomicops_cas_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.CASH.callArgs_ok
  | cbnz_aarch64_instrs_branch_conditional_compare => fun _ h => by
    cases h; exact Impl.Forms.Branch.CBNZ.callArgs_ok
  | cbz_aarch64_instrs_branch_conditional_compare => fun _ h => by
    cases h; exact Impl.Forms.Branch.CBZ.callArgs_ok
  | ccmn_reg_aarch64_instrs_integer_conditional_compare_register => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ccmp_reg_aarch64_instrs_integer_conditional_compare_register => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ccmn_imm_aarch64_instrs_integer_conditional_compare_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ccmp_imm_aarch64_instrs_integer_conditional_compare_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | cfinv_aarch64_instrs_integer_flags_cfinv => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | cls_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cls.callArgs_ok
  | clz_advsimd_aarch64_instrs_vector_arithmetic_unary_clsz => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Clz.callArgs_ok
  | cls_int_aarch64_instrs_integer_arithmetic_cnt => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | clz_int_aarch64_instrs_integer_arithmetic_cnt => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmeqZeroScalar.callArgs_ok
  | cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmeqZero.callArgs_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgeZeroScalar.callArgs_ok
  | cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgeZero.callArgs_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgtZeroScalar.callArgs_ok
  | cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgtZero.callArgs_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmleZeroScalar.callArgs_ok
  | cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmleZero.callArgs_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.CmeqRegScalar.callArgs_ok
  | cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.CmeqReg.callArgs_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmtstScalar.callArgs_ok
  | cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cmtst.callArgs_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgeRegScalar.callArgs_ok
  | cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgeReg.callArgs_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgtRegScalar.callArgs_ok
  | cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmgtReg.callArgs_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmhiScalar.callArgs_ok
  | cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cmhi.callArgs_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmhsScalar.callArgs_ok
  | cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cmhs.callArgs_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmltZeroScalar.callArgs_ok
  | cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.CmltZero.callArgs_ok
  | cnt_aarch64_instrs_integer_arithmetic_unary_cnt => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | cnt_advsimd_aarch64_instrs_vector_arithmetic_unary_cnt => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Cnt.callArgs_ok
  | crc32_aarch64_instrs_integer_crc => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | crc32c_aarch64_instrs_integer_crc => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | csel_aarch64_instrs_integer_conditional_select => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | csinc_aarch64_instrs_integer_conditional_select => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | csinv_aarch64_instrs_integer_conditional_select => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | csneg_aarch64_instrs_integer_conditional_select => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ctz_aarch64_instrs_integer_arithmetic_unary_ctz => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | dcps1_aarch64_instrs_system_exceptions_debug_exception => fun _ h => nomatch h
  | dcps2_aarch64_instrs_system_exceptions_debug_exception => fun _ h => nomatch h
  | dcps3_aarch64_instrs_system_exceptions_debug_exception => fun _ h => nomatch h
  | dmb_aarch64_instrs_system_barriers_dmb => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | drps_aarch64_instrs_branch_unconditional_dret => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | dsb_aarch64_instrs_system_barriers_dsb => fun _ h => by
    cases h; exact Impl.Forms.System.Dsb.callArgs_ok
  | dsb_aarch64_instrs_system_barriers_dsb_nxs => fun _ h => by
    cases h; exact Impl.Forms.System.DsbNxs.callArgs_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.DupScalar.callArgs_ok
  | dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.DupVector.callArgs_ok
  | dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.DupGeneral.callArgs_ok
  | eor3_advsimd_aarch64_instrs_vector_crypto_sha3_eor3 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.EOR3.callArgs_ok
  | eret_aarch64_instrs_branch_unconditional_eret => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ereta_aarch64_instrs_branch_unconditional_eret => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ext_advsimd_aarch64_instrs_vector_transfer_vector_extract => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Ext.callArgs_ok
  | extr_aarch64_instrs_integer_ins_ext_extract_immediate => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | fabs_float_aarch64_instrs_float_arithmetic_unary => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fabs.callArgs_ok
  | fmov_float_aarch64_instrs_float_arithmetic_unary => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fmov.callArgs_ok
  | fneg_float_aarch64_instrs_float_arithmetic_unary => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fneg.callArgs_ok
  | fccmp_float_aarch64_instrs_float_compare_cond => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fccmp.callArgs_ok
  | fccmpe_float_aarch64_instrs_float_compare_cond => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fccmpe.callArgs_ok
  | fcmp_float_aarch64_instrs_float_compare_uncond => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcmp.callArgs_ok
  | fcmpe_float_aarch64_instrs_float_compare_uncond => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcmpe.callArgs_ok
  | fcsel_float_aarch64_instrs_float_move_fp_select => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcsel.callArgs_ok
  | fcvt_float_aarch64_instrs_float_convert_fp => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvt.callArgs_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtasHalfScalar.callArgs_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtasFullScalar.callArgs_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtasHalfVector.callArgs_ok
  | fcvtas_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtasFullVector.callArgs_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtauHalfScalar.callArgs_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtauFullScalar.callArgs_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_tieaway_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtauHalfVector.callArgs_ok
  | fcvtau_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_tieaway_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtauFullVector.callArgs_ok
  | fcvtas_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtas.callArgs_ok
  | fcvtau_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtau.callArgs_ok
  | fcvtms_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtms.callArgs_ok
  | fcvtmu_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtmu.callArgs_ok
  | fcvtns_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtns.callArgs_ok
  | fcvtnu_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtnu.callArgs_ok
  | fcvtps_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtps.callArgs_ok
  | fcvtpu_float_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtpu.callArgs_ok
  | fcvtzs_float_int_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtzs.callArgs_ok
  | fcvtzu_float_int_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtzu.callArgs_ok
  | fjcvtzs_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fjcvtzs.callArgs_ok
  | fmov_float_gen_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FmovGen.callArgs_ok
  | scvtf_float_int_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Scvtf.callArgs_ok
  | ucvtf_float_int_aarch64_instrs_float_convert_int => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Ucvtf.callArgs_ok
  | fcvtl_advsimd_aarch64_instrs_vector_arithmetic_unary_float_widen => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtl.callArgs_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtmsHalfScalar.callArgs_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtmsFullScalar.callArgs_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtmsHalfVector.callArgs_ok
  | fcvtms_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtmsFullVector.callArgs_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtmuHalfScalar.callArgs_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtmuFullScalar.callArgs_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtmuHalfVector.callArgs_ok
  | fcvtmu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtmuFullVector.callArgs_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtnsHalfScalar.callArgs_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtnsFullScalar.callArgs_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtnsHalfVector.callArgs_ok
  | fcvtns_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtnsFullVector.callArgs_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtnuHalfScalar.callArgs_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtnuFullScalar.callArgs_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtnuHalfVector.callArgs_ok
  | fcvtnu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtnuFullVector.callArgs_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtpsHalfScalar.callArgs_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtpsFullScalar.callArgs_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtpsHalfVector.callArgs_ok
  | fcvtps_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtpsFullVector.callArgs_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtpuHalfScalar.callArgs_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtpuFullScalar.callArgs_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtpuHalfVector.callArgs_ok
  | fcvtpu_advsimd_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtpuFullVector.callArgs_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzsHalfScalar.callArgs_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzsFullScalar.callArgs_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzsHalfVector.callArgs_ok
  | fcvtzs_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzsFullVector.callArgs_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzuHalfScalar.callArgs_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzuFullScalar.callArgs_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzuHalfVector.callArgs_ok
  | fcvtzu_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_float_bulk_simd
    => fun _ h => by
      cases h; exact Impl.Forms.ScalarFP.FcvtzuFullVector.callArgs_ok
  | fcvtn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_narrow => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fcvtn.callArgs_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtxnScalar.callArgs_ok
  | fcvtxn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_xtn_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FcvtxnVector.callArgs_ok
  | fcvtzs_float_fix_aarch64_instrs_float_convert_fix => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ToIntScaled.Fcvtzs.callArgs_ok
  | fcvtzu_float_fix_aarch64_instrs_float_convert_fix => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ToIntScaled.Fcvtzu.callArgs_ok
  | scvtf_float_fix_aarch64_instrs_float_convert_fix => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FromIntScaled.Scvtf.callArgs_ok
  | ucvtf_float_fix_aarch64_instrs_float_convert_fix => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FromIntScaled.Ucvtf.callArgs_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledToFixed.FcvtzsScalar.callArgs_ok
  | fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledToFixed.FcvtzsVector.callArgs_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledToFixed.FcvtzuScalar.callArgs_ok
  | fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledToFixed.FcvtzuVector.callArgs_ok
  | fmov_advsimd_aarch64_instrs_vector_fp16_movi => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.FmovHalfImmediate.callArgs_ok
  | fmov_advsimd_aarch64_instrs_vector_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.FmovImmediate.callArgs_ok
  | fmov_float_imm_aarch64_instrs_float_move_fp_imm => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.FmovImm.callArgs_ok
  | frint32x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegralN.Frint32x.callArgs_ok
  | frint32z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegralN.Frint32z.callArgs_ok
  | frint64x_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegralN.Frint64x.callArgs_ok
  | frint64z_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegralN.Frint64z.callArgs_ok
  | frint32x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegralN.Frint32x.callArgs_ok
  | frint32z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegralN.Frint32z.callArgs_ok
  | frint64x_float_aarch64_instrs_float_arithmetic_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegralN.Frint64x.callArgs_ok
  | frint64z_float_aarch64_instrs_float_arithmetic_round_frint_32_64 => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegralN.Frint64z.callArgs_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintAHalf.callArgs_ok
  | frinta_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintAVector.callArgs_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintIHalf.callArgs_ok
  | frinti_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintIVector.callArgs_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintMHalf.callArgs_ok
  | frintm_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintMVector.callArgs_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintNHalf.callArgs_ok
  | frintn_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintNVector.callArgs_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintPHalf.callArgs_ok
  | frintp_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintPVector.callArgs_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintXHalf.callArgs_ok
  | frintx_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintXVector.callArgs_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_fp16_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintZHalf.callArgs_ok
  | frintz_advsimd_aarch64_instrs_vector_arithmetic_unary_float_round => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdRoundIntegral.FrintZVector.callArgs_ok
  | frinta_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintA.callArgs_ok
  | frinti_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintI.callArgs_ok
  | frintm_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintM.callArgs_ok
  | frintn_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintN.callArgs_ok
  | frintp_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintP.callArgs_ok
  | frintx_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintX.callArgs_ok
  | frintz_float_aarch64_instrs_float_arithmetic_round_frint => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.ScalarRoundIntegral.FrintZ.callArgs_ok
  | hlt_aarch64_instrs_system_exceptions_debug_halt => fun _ h => by
    cases h; exact Impl.Forms.System.Hlt.callArgs_ok
  | hvc_aarch64_instrs_system_exceptions_runtime_hvc => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.InsVector.callArgs_ok
  | ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.InsGeneral.callArgs_ok
  | isb_aarch64_instrs_system_barriers_isb => fun _ h => by
    cases h; exact Impl.Forms.System.Isb.callArgs_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1Lane.callArgs_ok
  | ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1LanePost.callArgs_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1Replicate.callArgs_ok
  | ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1ReplicatePost.callArgs_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2Lane.callArgs_ok
  | ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2LanePost.callArgs_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2Replicate.callArgs_ok
  | ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2ReplicatePost.callArgs_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3Lane.callArgs_ok
  | ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3LanePost.callArgs_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3Replicate.callArgs_ok
  | ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3ReplicatePost.callArgs_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4Lane.callArgs_ok
  | ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4LanePost.callArgs_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4Replicate.callArgs_ok
  | ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4ReplicatePost.callArgs_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St1Lane.callArgs_ok
  | st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St1LanePost.callArgs_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St2Lane.callArgs_ok
  | st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St2LanePost.callArgs_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St3Lane.callArgs_ok
  | st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St3LanePost.callArgs_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St4Lane.callArgs_ok
  | st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St4LanePost.callArgs_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1.callArgs_ok
  | ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld1MultiplePost.callArgs_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2.callArgs_ok
  | ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld2MultiplePost.callArgs_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3.callArgs_ok
  | ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld3MultiplePost.callArgs_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4.callArgs_ok
  | ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.Ld4MultiplePost.callArgs_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St1.callArgs_ok
  | st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St1MultiplePost.callArgs_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St2.callArgs_ok
  | st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St2MultiplePost.callArgs_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St3.callArgs_ok
  | st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St3MultiplePost.callArgs_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St4.callArgs_ok
  | st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc => fun _ h => by
    cases h; exact Impl.Forms.SimdStructure.St4MultiplePost.callArgs_ok
  | ld64b_aarch64_instrs_memory_atomicops_ld_acc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ld64b.callArgs_ok
  | ldadd_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDADD.callArgs_ok
  | ldaddb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDADDB.callArgs_ok
  | ldaddh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDADDH.callArgs_ok
  | ldclr_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDCLR.callArgs_ok
  | ldclrb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDCLRB.callArgs_ok
  | ldclrh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDCLRH.callArgs_ok
  | ldeor_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDEOR.callArgs_ok
  | ldeorb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDEORB.callArgs_ok
  | ldeorh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDEORH.callArgs_ok
  | ldset_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSET.callArgs_ok
  | ldsetb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSETB.callArgs_ok
  | ldseth_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSETH.callArgs_ok
  | ldsmax_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMAX.callArgs_ok
  | ldsmaxb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMAXB.callArgs_ok
  | ldsmaxh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMAXH.callArgs_ok
  | ldsmin_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMIN.callArgs_ok
  | ldsminb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMINB.callArgs_ok
  | ldsminh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSMINH.callArgs_ok
  | ldumax_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMAX.callArgs_ok
  | ldumaxb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMAXB.callArgs_ok
  | ldumaxh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMAXH.callArgs_ok
  | ldumin_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMIN.callArgs_ok
  | lduminb_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMINB.callArgs_ok
  | lduminh_aarch64_instrs_memory_atomicops_ld => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDUMINH.callArgs_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPR.callArgs_ok
  | ldapr_aarch64_instrs_memory_ordered_rcpc_writeback => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPR_WB.callArgs_ok
  | ldaprb_aarch64_instrs_memory_ordered_rcpc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPRB.callArgs_ok
  | ldaprh_aarch64_instrs_memory_ordered_rcpc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPRH.callArgs_ok
  | ldapur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPUR.callArgs_ok
  | ldapurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURB.callArgs_ok
  | ldapurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURH.callArgs_ok
  | ldapursb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURSB.callArgs_ok
  | ldapursh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURSH.callArgs_ok
  | ldapursw_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAPURSW.callArgs_ok
  | stlur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLUR.callArgs_ok
  | stlurb_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLURB.callArgs_ok
  | stlurh_aarch64_instrs_memory_single_general_immediate_signed_offset_lda_stl => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLURH.callArgs_ok
  | ldapur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
    => fun _ h => by
      cases h; exact Impl.Forms.SimdFpOrdered.Ldapur.callArgs_ok
  | stlur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered
    => fun _ h => by
      cases h; exact Impl.Forms.SimdFpOrdered.Stlur.callArgs_ok
  | ldar_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDAR.callArgs_ok
  | ldarb_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDARB.callArgs_ok
  | ldarh_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDARH.callArgs_ok
  | ldlar_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDLAR.callArgs_ok
  | ldlarb_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDLARB.callArgs_ok
  | ldlarh_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.LDLARH.callArgs_ok
  | stllr_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLLR.callArgs_ok
  | stllrb_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLLRB.callArgs_ok
  | stllrh_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLLRH.callArgs_ok
  | stlr_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLR.callArgs_ok
  | stlr_aarch64_instrs_memory_ordered_writeback => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLR_WB.callArgs_ok
  | stlrb_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLRB.callArgs_ok
  | stlrh_aarch64_instrs_memory_ordered => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ordered.STLRH.callArgs_ok
  | ldaxp_aarch64_instrs_memory_exclusive_pair => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDAXP.callArgs_ok
  | ldxp_aarch64_instrs_memory_exclusive_pair => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDXP.callArgs_ok
  | stlxp_aarch64_instrs_memory_exclusive_pair => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STLXP.callArgs_ok
  | stxp_aarch64_instrs_memory_exclusive_pair => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STXP.callArgs_ok
  | ldaxr_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDAXR.callArgs_ok
  | ldaxrb_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDAXRB.callArgs_ok
  | ldaxrh_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDAXRH.callArgs_ok
  | ldxr_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDXR.callArgs_ok
  | ldxrb_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDXRB.callArgs_ok
  | ldxrh_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.LDXRH.callArgs_ok
  | stlxr_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STLXR.callArgs_ok
  | stlxrb_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STLXRB.callArgs_ok
  | stlxrh_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STLXRH.callArgs_ok
  | stxr_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STXR.callArgs_ok
  | stxrb_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STXRB.callArgs_ok
  | stxrh_aarch64_instrs_memory_exclusive_single => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Exclusive.STXRH.callArgs_ok
  | ldclrp_aarch64_instrs_memory_atomicops_ld_128_ldclrp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDCLRP.callArgs_ok
  | ldnp_gen_aarch64_instrs_memory_pair_general_no_alloc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldnp.callArgs_ok
  | stnp_gen_aarch64_instrs_memory_pair_general_no_alloc => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Stnp.callArgs_ok
  | ldnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.Ldnp.callArgs_ok
  | stnp_fpsimd_aarch64_instrs_memory_pair_simdfp_no_alloc => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.Stnp.callArgs_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.LdpPost.callArgs_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.LdpPre.callArgs_ok
  | ldp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.LdpOffset.callArgs_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_post_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.StpPost.callArgs_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.StpPre.callArgs_ok
  | stp_fpsimd_aarch64_instrs_memory_pair_simdfp_offset => fun _ h => by
    cases h; exact Impl.Forms.SimdFpPair.StpOffset.callArgs_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpPost.callArgs_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpPre.callArgs_ok
  | ldp_gen_aarch64_instrs_memory_pair_general_offset => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpOffset.callArgs_ok
  | ldpsw_aarch64_instrs_memory_pair_general_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpswPost.callArgs_ok
  | ldpsw_aarch64_instrs_memory_pair_general_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpswPre.callArgs_ok
  | ldpsw_aarch64_instrs_memory_pair_general_offset => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdpswOffset.callArgs_ok
  | stp_gen_aarch64_instrs_memory_pair_general_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StpPost.callArgs_ok
  | stp_gen_aarch64_instrs_memory_pair_general_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StpPre.callArgs_ok
  | stp_gen_aarch64_instrs_memory_pair_general_offset => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StpOffset.callArgs_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.LdrPost.callArgs_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.LdrPre.callArgs_ok
  | ldr_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.SimdFpUnsigned.Ldr.callArgs_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.StrPost.callArgs_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.StrPre.callArgs_ok
  | str_imm_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.SimdFpUnsigned.Str.callArgs_ok
  | ldr_lit_gen_aarch64_instrs_memory_literal_general => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrLit.callArgs_ok
  | ldrsw_lit_aarch64_instrs_memory_literal_general => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswLit.callArgs_ok
  | prfm_lit_aarch64_instrs_memory_literal_general => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.PrfmLit.callArgs_ok
  | ldr_lit_fpsimd_aarch64_instrs_memory_literal_simdfp => fun _ h => by
    cases h; exact Impl.Forms.SimdFpLiteral.callArgs_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrImmPost.callArgs_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrImmPre.callArgs_ok
  | ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrImmU.callArgs_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrbImmPost.callArgs_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrbImmPre.callArgs_ok
  | ldrb_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrbImmU.callArgs_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrhImmPost.callArgs_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrhImmPre.callArgs_ok
  | ldrh_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrhImmU.callArgs_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrsbImmPost.callArgs_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrsbImmPre.callArgs_ok
  | ldrsb_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrsbImmU.callArgs_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrshImmPost.callArgs_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrshImmPre.callArgs_ok
  | ldrsh_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrshImmU.callArgs_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswImmPost.callArgs_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswImmPre.callArgs_ok
  | ldrsw_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswImmU.callArgs_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrImmPost.callArgs_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrImmPre.callArgs_ok
  | str_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrImmU.callArgs_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrbImmPost.callArgs_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrbImmPre.callArgs_ok
  | strb_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrbImmU.callArgs_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_post_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrhImmPost.callArgs_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_signed_pre_idx => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrhImmPre.callArgs_ok
  | strh_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrhImmU.callArgs_ok
  | ldr_reg_gen_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrReg.callArgs_ok
  | ldrb_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrbReg.callArgs_ok
  | ldrh_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrhReg.callArgs_ok
  | ldrsb_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrsbReg.callArgs_ok
  | ldrsh_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrshReg.callArgs_ok
  | ldrsw_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.LdrswReg.callArgs_ok
  | prfm_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.PrfmReg.callArgs_ok
  | str_reg_gen_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrReg.callArgs_ok
  | strb_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrbReg.callArgs_ok
  | strh_reg_aarch64_instrs_memory_single_general_register => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.StrhReg.callArgs_ok
  | ldr_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register => fun _ h => by
    cases h; exact Impl.Forms.SimdFpRegister.Ldr.callArgs_ok
  | str_reg_fpsimd_aarch64_instrs_memory_single_simdfp_register => fun _ h => by
    cases h; exact Impl.Forms.SimdFpRegister.Str.callArgs_ok
  | ldra_aarch64_instrs_memory_single_general_immediate_signed_pac => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldra.callArgs_ok
  | ldsetp_aarch64_instrs_memory_atomicops_ld_128_ldsetp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.LDSETP.callArgs_ok
  | ldtr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtr.callArgs_ok
  | ldtrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrb.callArgs_ok
  | ldtrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrh.callArgs_ok
  | ldtrsb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrsb.callArgs_ok
  | ldtrsh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrsh.callArgs_ok
  | ldtrsw_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldtrsw.callArgs_ok
  | sttr_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sttr.callArgs_ok
  | sttrb_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sttrb.callArgs_ok
  | sttrh_aarch64_instrs_memory_single_general_immediate_signed_offset_unpriv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sttrh.callArgs_ok
  | ldur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.Ldur.callArgs_ok
  | stur_fpsimd_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.SimdFpImmediate.Stur.callArgs_ok
  | ldur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldur.callArgs_ok
  | ldurb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldurb.callArgs_ok
  | ldurh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldurh.callArgs_ok
  | ldursb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldursb.callArgs_ok
  | ldursh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldursh.callArgs_ok
  | ldursw_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Ldursw.callArgs_ok
  | prfum_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Prfum.callArgs_ok
  | stur_gen_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Stur.callArgs_ok
  | sturb_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sturb.callArgs_ok
  | sturh_aarch64_instrs_memory_single_general_immediate_signed_offset_normal => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Sturh.callArgs_ok
  | madd_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | msub_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MlaVector.callArgs_ok
  | mls_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MlsVector.callArgs_ok
  | mla_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MlaElement.callArgs_ok
  | mls_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MlsElement.callArgs_ok
  | movk_aarch64_instrs_integer_ins_ext_insert_movewide => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | movn_aarch64_instrs_integer_ins_ext_insert_movewide => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | movz_aarch64_instrs_integer_ins_ext_insert_movewide => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | mrs_aarch64_instrs_system_register_system => fun _ h => nomatch h
  | msr_reg_aarch64_instrs_system_register_system => fun _ h => nomatch h
  | msr_imm_aarch64_instrs_system_register_cpsr => fun _ h => nomatch h
  | mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MulVector.callArgs_ok
  | pmul_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.PmulVector.callArgs_ok
  | mul_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.MulElement.callArgs_ok
  | not_advsimd_aarch64_instrs_vector_arithmetic_unary_not => fun _ h => by
    cases h; exact Impl.Forms.VectorLogical.Not.callArgs_ok
  | pacda_aarch64_instrs_integer_pac_pacda_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacda.callArgs_ok
  | pacdb_aarch64_instrs_integer_pac_pacdb_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacdb.callArgs_ok
  | pacga_aarch64_instrs_integer_pac_pacga_dp_2src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacga.callArgs_ok
  | pacia_aarch64_instrs_integer_pac_pacia_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacia.callArgs_ok
  | pacia_aarch64_instrs_integer_pac_pacia_hint => fun _ h => by
    cases h; exact Impl.Forms.System.PaciaHint.callArgs_ok
  | pacib_aarch64_instrs_integer_pac_pacib_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Pacib.callArgs_ok
  | pacib_aarch64_instrs_integer_pac_pacib_hint => fun _ h => by
    cases h; exact Impl.Forms.System.PacibHint.callArgs_ok
  | pmull_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_mul_poly => fun _ h => by
    cases h; exact Impl.Forms.Crypto.PMULL.callArgs_ok
  | prfm_imm_aarch64_instrs_memory_single_general_immediate_unsigned => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.PrfmImm.callArgs_ok
  | rax1_advsimd_aarch64_instrs_vector_crypto_sha3_rax1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.RAX1.callArgs_ok
  | rbit_advsimd_aarch64_instrs_vector_arithmetic_unary_rbit => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rbit.callArgs_ok
  | rbit_int_aarch64_instrs_integer_arithmetic_rbit => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | rev_aarch64_instrs_integer_arithmetic_rev => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | rev16_int_aarch64_instrs_integer_arithmetic_rev => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | rev32_int_aarch64_instrs_integer_arithmetic_rev => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | rev16_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rev16.callArgs_ok
  | rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rev32.callArgs_ok
  | rev64_advsimd_aarch64_instrs_vector_arithmetic_unary_rev => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rev64.callArgs_ok
  | rmif_aarch64_instrs_integer_flags_rmif => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | rprfm_reg_aarch64_instrs_memory_single_general_range => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Rprfm.callArgs_ok
  | rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Rshrn.callArgs_ok
  | shrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Shrn.callArgs_ok
  | saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SabaVector.callArgs_ok
  | sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SabdVector.callArgs_ok
  | uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UabaVector.callArgs_ok
  | uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UabdVector.callArgs_ok
  | sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SabalVector.callArgs_ok
  | sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SabdlVector.callArgs_ok
  | uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UabalVector.callArgs_ok
  | uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UabdlVector.callArgs_ok
  | sadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Sadalp.callArgs_ok
  | saddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Saddlp.callArgs_ok
  | uadalp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uadalp.callArgs_ok
  | uaddlp_advsimd_aarch64_instrs_vector_arithmetic_unary_add_pairwise => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uaddlp.callArgs_ok
  | saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Saddl.callArgs_ok
  | ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ssubl.callArgs_ok
  | uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uaddl.callArgs_ok
  | usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Usubl.callArgs_ok
  | saddlv_advsimd_aarch64_instrs_vector_reduce_add_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Saddlv.callArgs_ok
  | uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uaddlv.callArgs_ok
  | saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Saddw.callArgs_ok
  | ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ssubw.callArgs_ok
  | uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uaddw.callArgs_ok
  | usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Usubw.callArgs_ok
  | sb_aarch64_instrs_system_barriers_sb => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledFromFixed.ScvtfScalar.callArgs_ok
  | scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledFromFixed.ScvtfVector.callArgs_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledFromFixed.UcvtfScalar.callArgs_ok
  | ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdScaledFromFixed.UcvtfVector.callArgs_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarHalf.callArgs_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfScalarFloat.callArgs_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorHalf.callArgs_ok
  | scvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.ScvtfVectorFloat.callArgs_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarHalf.callArgs_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_sisd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfScalarFloat.callArgs_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_fp16_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorHalf.callArgs_ok
  | ucvtf_advsimd_int_aarch64_instrs_vector_arithmetic_unary_float_conv_int_simd => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.SimdUnscaledFromFixed.UcvtfVectorFloat.callArgs_ok
  | sdiv_aarch64_instrs_integer_arithmetic_div => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | udiv_aarch64_instrs_integer_arithmetic_div => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SdotVector.callArgs_ok
  | udot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UdotVector.callArgs_ok
  | sdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SdotElement.callArgs_ok
  | udot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_dotp => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UdotElement.callArgs_ok
  | setf_aarch64_instrs_integer_flags_setf => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sha1c_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_choose => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1C.callArgs_ok
  | sha1h_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_hash => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1H.callArgs_ok
  | sha1m_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_majority => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1M.callArgs_ok
  | sha1p_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_hash_parity => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1P.callArgs_ok
  | sha1su0_advsimd_aarch64_instrs_vector_crypto_sha3op_sha1_sched0 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1SU0.callArgs_ok
  | sha1su1_advsimd_aarch64_instrs_vector_crypto_sha2op_sha1_sched1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA1SU1.callArgs_ok
  | sha256h_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA256H.callArgs_ok
  | sha256h2_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_hash => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA256H2.callArgs_ok
  | sha256su0_advsimd_aarch64_instrs_vector_crypto_sha2op_sha256_sched0 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA256SU0.callArgs_ok
  | sha256su1_advsimd_aarch64_instrs_vector_crypto_sha3op_sha256_sched1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA256SU1.callArgs_ok
  | sha512h_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA512H.callArgs_ok
  | sha512h2_advsimd_aarch64_instrs_vector_crypto_sha512_sha512h2 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA512H2.callArgs_ok
  | sha512su0_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su0 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA512SU0.callArgs_ok
  | sha512su1_advsimd_aarch64_instrs_vector_crypto_sha512_sha512su1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SHA512SU1.callArgs_ok
  | shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.ShaddVector.callArgs_ok
  | uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UhaddVector.callArgs_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.ShlScalar.callArgs_ok
  | shl_advsimd_aarch64_instrs_vector_shift_left_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.ShlVector.callArgs_ok
  | shll_advsimd_aarch64_instrs_vector_arithmetic_unary_shift => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Shll.callArgs_ok
  | shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.ShsubVector.callArgs_ok
  | uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UhsubVector.callArgs_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SliScalar.callArgs_ok
  | sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SliVector.callArgs_ok
  | sm3partw1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3PARTW1.callArgs_ok
  | sm3partw2_advsimd_aarch64_instrs_vector_crypto_sm3_sm3partw2 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3PARTW2.callArgs_ok
  | sm3ss1_advsimd_aarch64_instrs_vector_crypto_sm3_sm3ss1 => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3SS1.callArgs_ok
  | sm3tt1a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1a => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3TT1A.callArgs_ok
  | sm3tt1b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt1b => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3TT1B.callArgs_ok
  | sm3tt2a_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2a => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3TT2A.callArgs_ok
  | sm3tt2b_advsimd_aarch64_instrs_vector_crypto_sm3_sm3tt2b => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM3TT2B.callArgs_ok
  | sm4e_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enc => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM4E.callArgs_ok
  | sm4ekey_advsimd_aarch64_instrs_vector_crypto_sm4_sm4enckey => fun _ h => by
    cases h; exact Impl.Forms.Crypto.SM4EKEY.callArgs_ok
  | smaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | smsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | umaddl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | umsubl_aarch64_instrs_integer_arithmetic_mul_widening_32_64 => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | smax_reg_aarch64_instrs_integer_arithmetic_max_min_smax_reg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmaxVector.callArgs_ok
  | smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SminVector.callArgs_ok
  | umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmaxVector.callArgs_ok
  | umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UminVector.callArgs_ok
  | smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Smaxp.callArgs_ok
  | sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Sminp.callArgs_ok
  | umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Umaxp.callArgs_ok
  | uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uminp.callArgs_ok
  | smaxv_advsimd_aarch64_instrs_vector_reduce_int_max => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Smaxv.callArgs_ok
  | sminv_advsimd_aarch64_instrs_vector_reduce_int_max => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Sminv.callArgs_ok
  | umaxv_advsimd_aarch64_instrs_vector_reduce_int_max => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Umaxv.callArgs_ok
  | uminv_advsimd_aarch64_instrs_vector_reduce_int_max => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Uminv.callArgs_ok
  | smc_aarch64_instrs_system_exceptions_runtime_smc => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | smin_reg_aarch64_instrs_integer_arithmetic_max_min_smin_reg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmlalVector.callArgs_ok
  | smlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmlslVector.callArgs_ok
  | umlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmlalVector.callArgs_ok
  | umlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmlslVector.callArgs_ok
  | smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmlalElement.callArgs_ok
  | smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmlslElement.callArgs_ok
  | umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmlalElement.callArgs_ok
  | umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmlslElement.callArgs_ok
  | smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.Smov.callArgs_ok
  | smulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | umulh_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmullVector.callArgs_ok
  | umull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmullVector.callArgs_ok
  | smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SmullElement.callArgs_ok
  | umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UmullElement.callArgs_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqabsScalar.callArgs_ok
  | sqabs_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqabsVector.callArgs_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqnegScalar.callArgs_ok
  | sqneg_advsimd_aarch64_instrs_vector_arithmetic_unary_diff_neg_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqnegVector.callArgs_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqaddScalar.callArgs_ok
  | sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqaddVector.callArgs_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UqaddScalar.callArgs_ok
  | uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UqaddVector.callArgs_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlalIndexedScalar.callArgs_ok
  | sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlalIndexedVector.callArgs_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlslIndexedScalar.callArgs_ok
  | sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlslIndexedVector.callArgs_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlalScalar.callArgs_ok
  | sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlalVector.callArgs_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlslScalar.callArgs_ok
  | sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmlslVector.callArgs_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmulhScalar.callArgs_ok
  | sqdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmulhVector.callArgs_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmulhScalar.callArgs_ok
  | sqrdmulh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmulhVector.callArgs_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmulhElementScalar.callArgs_ok
  | sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmulhElementVector.callArgs_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmulhElementScalar.callArgs_ok
  | sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmulhElementVector.callArgs_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmullScalar.callArgs_ok
  | sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmullVector.callArgs_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmullIndexedScalar.callArgs_ok
  | sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqdmullIndexedVector.callArgs_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlahScalar.callArgs_ok
  | sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlahVector.callArgs_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlshScalar.callArgs_ok
  | sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlshVector.callArgs_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlahElementScalar.callArgs_ok
  | sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlahElementVector.callArgs_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlshElementScalar.callArgs_ok
  | sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqrdmlshElementVector.callArgs_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshlScalar.callArgs_ok
  | sqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshlVector.callArgs_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshlScalar.callArgs_ok
  | sqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshlVector.callArgs_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrshlScalar.callArgs_ok
  | srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrshlVector.callArgs_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SshlScalar.callArgs_ok
  | sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SshlVector.callArgs_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqrshlScalar.callArgs_ok
  | uqrshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqrshlVector.callArgs_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshlScalar.callArgs_ok
  | uqshl_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshlVector.callArgs_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrshlScalar.callArgs_ok
  | urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrshlVector.callArgs_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UshlScalar.callArgs_ok
  | ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ushl.callArgs_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshrnScalar.callArgs_ok
  | sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshrnVector.callArgs_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshrnScalar.callArgs_ok
  | sqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshrnVector.callArgs_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqrshrnScalar.callArgs_ok
  | uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqrshrnVector.callArgs_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshrnScalar.callArgs_ok
  | uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshrnVector.callArgs_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshrunScalar.callArgs_ok
  | sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqrshrunVector.callArgs_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshrunScalar.callArgs_ok
  | sqshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshrunVector.callArgs_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshlImmediateScalar.callArgs_ok
  | sqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshlImmediateVector.callArgs_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshluImmediateScalar.callArgs_ok
  | sqshlu_advsimd_aarch64_instrs_vector_shift_left_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqshluImmediateVector.callArgs_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshlImmediateScalar.callArgs_ok
  | uqshl_advsimd_imm_aarch64_instrs_vector_shift_left_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqshlImmediateVector.callArgs_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqsubScalar.callArgs_ok
  | sqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SqsubVector.callArgs_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_sisd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UqsubScalar.callArgs_ok
  | uqsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_saturating_simd
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UqsubVector.callArgs_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqxtnScalar.callArgs_ok
  | sqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqxtnVector.callArgs_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqxtnScalar.callArgs_ok
  | uqxtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sat_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UqxtnVector.callArgs_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqxtunScalar.callArgs_ok
  | sqxtun_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_sqxtun_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SqxtunVector.callArgs_ok
  | srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SrhaddVector.callArgs_ok
  | urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UrhaddVector.callArgs_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SriScalar.callArgs_ok
  | sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SriVector.callArgs_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrshrScalar.callArgs_ok
  | srshr_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrshrVector.callArgs_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrsraScalar.callArgs_ok
  | srsra_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SrsraVector.callArgs_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SshrScalar.callArgs_ok
  | sshr_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SshrVector.callArgs_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SsraScalar.callArgs_ok
  | ssra_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SsraVector.callArgs_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrshrScalar.callArgs_ok
  | urshr_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrshrVector.callArgs_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrsraScalar.callArgs_ok
  | ursra_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UrsraVector.callArgs_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UshrScalar.callArgs_ok
  | ushr_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UshrVector.callArgs_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UsraScalar.callArgs_ok
  | usra_advsimd_aarch64_instrs_vector_shift_right_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UsraVector.callArgs_ok
  | sshll_advsimd_aarch64_instrs_vector_shift_left_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Sshll.callArgs_ok
  | ushll_advsimd_aarch64_instrs_vector_shift_left_long => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ushll.callArgs_ok
  | st64b_aarch64_instrs_memory_atomicops_st_acc_st64b => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.St64b.callArgs_ok
  | st64bv_aarch64_instrs_memory_atomicops_st_acc_st64bv => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.St64bv.callArgs_ok
  | st64bv0_aarch64_instrs_memory_atomicops_st_acc_st64bv0 => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.St64bv0.callArgs_ok
  | subp_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddress => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | subps_aarch64_instrs_integer_arithmetic_pointer_mcsubtracttaggedaddresssetflags => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | sudot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.SudotElement.callArgs_ok
  | usdot_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mat_mul_int_dotp
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UsdotElement.callArgs_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SuqaddScalar.callArgs_ok
  | suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.SuqaddVector.callArgs_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UsqaddScalar.callArgs_ok
  | usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.UsqaddVector.callArgs_ok
  | svc_aarch64_instrs_system_exceptions_runtime_svc => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | swp_aarch64_instrs_memory_atomicops_swp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.SWP.callArgs_ok
  | swpb_aarch64_instrs_memory_atomicops_swp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.SWPB.callArgs_ok
  | swph_aarch64_instrs_memory_atomicops_swp => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.SWPH.callArgs_ok
  | swpp_aarch64_instrs_memory_atomicops_swp_128 => fun _ h => by
    cases h; exact Impl.Forms.LoadStore.Atomic.SWPP.callArgs_ok
  | sys_aarch64_instrs_system_sysops => fun _ h => nomatch h
  | sysl_aarch64_instrs_system_sysops => fun _ h => nomatch h
  | sysp_aarch64_instrs_system_sysops_128 => fun _ h => nomatch h
  | tbl_advsimd_aarch64_instrs_vector_transfer_vector_table => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.Tbl.callArgs_ok
  | tbx_advsimd_aarch64_instrs_vector_transfer_vector_table => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.Tbx.callArgs_ok
  | tbnz_aarch64_instrs_branch_conditional_test => fun _ h => by
    cases h; exact Impl.Forms.Branch.TBNZ.callArgs_ok
  | tbz_aarch64_instrs_branch_conditional_test => fun _ h => by
    cases h; exact Impl.Forms.Branch.TBZ.callArgs_ok
  | trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Trn1.callArgs_ok
  | trn2_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Trn2.callArgs_ok
  | udf_perm_undef_aarch64_instrs_udf => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | umax_reg_aarch64_instrs_integer_arithmetic_max_min_umax_reg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | umin_reg_aarch64_instrs_integer_arithmetic_max_min_umin_reg => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned => fun _ h => by
    cases h; exact Impl.Forms.VectorTransfer.Umov.callArgs_ok
  | urecpe_advsimd_aarch64_instrs_vector_arithmetic_unary_special_recip_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Urecpe.callArgs_ok
  | ursqrte_advsimd_aarch64_instrs_vector_arithmetic_unary_special_sqrt_est_int => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Ursqrte.callArgs_ok
  | uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Uzp1.callArgs_ok
  | uzp2_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Uzp2.callArgs_ok
  | wfet_aarch64_instrs_system_sysinstwithreg_wfet => fun _ h => nomatch h
  | wfit_aarch64_instrs_system_sysinstwithreg_wfit => fun _ h => nomatch h
  | xaflag_aarch64_instrs_integer_flags_xaflag => fun _ h => by
    cases h; exact callArgs_of_calls_local _ (Export.calls_ok _ _ rfl) rfl
  | xar_advsimd_aarch64_instrs_vector_crypto_sha3_xar => fun _ h => by
    cases h; exact Impl.Forms.Crypto.XAR.callArgs_ok
  | xpac_aarch64_instrs_integer_pac_strip_dp_1src => fun _ h => by
    cases h; exact Impl.Forms.IntegerPac.Xpac.callArgs_ok
  | xpac_aarch64_instrs_integer_pac_strip_hint => fun _ h => by
    cases h; exact Impl.Forms.System.XpacHint.callArgs_ok
  | xtn_advsimd_aarch64_instrs_vector_arithmetic_unary_extract_nosat => fun _ h => by
    cases h; exact Impl.Forms.VectorArithmetic.Xtn.callArgs_ok
  | zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Zip1.callArgs_ok
  | zip2_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip => fun _ h => by
    cases h; exact Impl.Forms.VectorPermute.Zip2.callArgs_ok
  | smmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.Smmla.callArgs_ok
  | ummla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.Ummla.callArgs_ok
  | usmmla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.Usmmla.callArgs_ok
  | usdot_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot
    => fun _ h => by
      cases h; exact Impl.Forms.VectorArithmetic.UsdotVector.callArgs_ok
  | CNTD_R_S__ => fun _ h => by cases h; exact Impl.Forms.Sve.Cntd.callArgs_ok
  | fadd_float_aarch64_instrs_float_arithmetic_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fadd.callArgs_ok
  | fdiv_float_aarch64_instrs_float_arithmetic_div => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fdiv.callArgs_ok
  | fmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fmadd.callArgs_ok
  | fmax_float_aarch64_instrs_float_arithmetic_max_min => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.MinMax.Fmax.callArgs_ok
  | fmaxnm_float_aarch64_instrs_float_arithmetic_max_min => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.MinMax.Fmaxnm.callArgs_ok
  | fmin_float_aarch64_instrs_float_arithmetic_max_min => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.MinMax.Fmin.callArgs_ok
  | fminnm_float_aarch64_instrs_float_arithmetic_max_min => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.MinMax.Fminnm.callArgs_ok
  | fmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.NegatedArithmetic.Fmsub.callArgs_ok
  | fmul_float_aarch64_instrs_float_arithmetic_mul_product => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fmul.callArgs_ok
  | fnmadd_float_aarch64_instrs_float_arithmetic_mul_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.NegatedArithmetic.Fnmadd.callArgs_ok
  | fnmsub_float_aarch64_instrs_float_arithmetic_mul_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.NegatedArithmetic.Fnmsub.callArgs_ok
  | fnmul_float_aarch64_instrs_float_arithmetic_mul_product => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.NegatedArithmetic.Fnmul.callArgs_ok
  | fsqrt_float_aarch64_instrs_float_arithmetic_unary => fun _ h => nomatch h
  | fsub_float_aarch64_instrs_float_arithmetic_add_sub => fun _ h => by
    cases h; exact Impl.Forms.ScalarFP.Fsub.callArgs_ok

end IsaWitness.Forms.Export
end
