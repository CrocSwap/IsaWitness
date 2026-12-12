/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.CheckedFamilies
public import IsaWitness.Std.Cycle.Proof.StaticFaultForm
public import IsaWitness.Std.Cycle.Proof.CheckedFpFamilies
public import IsaWitness.Std.Cycle.Proof.SaturatingExit0
public import IsaWitness.Std.Cycle.Proof.SaturatingExit1
public import IsaWitness.Std.Cycle.Proof.SaturatingExit2
public import IsaWitness.Std.Cycle.Proof.SaturatingExit3
public import IsaWitness.Std.Cycle.Proof.ExclPairExit
public import IsaWitness.Std.Base.Inventory.Enum
import all IsaWitness.Std.Base.Inventory.Enum.Defs
import all IsaWitness.Std.Forms.Table

/-! # CheckedTable: every form is in a checked list or in an explicit residual list

`checkedUnion` (705 forms) joins the checked lists: census 129, profile 73, static faults 205, integer 81
(`CheckedForms`), FP families 132, vector saturating 83 (`CheckedAccess`), exclusive pair 2 (`ExclPairExit`).
`residualForms` (80 forms) is what is left: system 43, branch 17 (pending l4-fidelity's branch
check) and SIMD structure loads 20. The one remaining form is `Forms.unsupported` (`FSQRT`). -/

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

@[expose] noncomputable def checkedUnion : List Form :=
  formsCensusFamilies ++ formsProfileFamilies ++ formsFaultFamilies ++ integerForms ++ formsFpFamilies ++ formsSaturating0 ++ formsSaturating1 ++ formsSaturating2 ++ formsSaturating3 ++ formsExclPair

@[expose] def residualSystem : List Form :=
  [.«autia_aarch64_instrs_integer_pac_autia_hint»,
   .«autib_aarch64_instrs_integer_pac_autib_hint»,
   .«brk_aarch64_instrs_system_exceptions_debug_breakpoint»,
   .«bti_aarch64_instrs_system_hints»,
   .«chkfeat_aarch64_instrs_system_hints»,
   .«clrbhb_aarch64_instrs_system_hints»,
   .«csdb_aarch64_instrs_system_hints»,
   .«dgh_aarch64_instrs_system_hints»,
   .«esb_aarch64_instrs_system_hints»,
   .«gcsb_aarch64_instrs_system_hints»,
   .«hint_aarch64_instrs_system_hints»,
   .«nop_aarch64_instrs_system_hints»,
   .«psb_aarch64_instrs_system_hints»,
   .«sev_aarch64_instrs_system_hints»,
   .«sevl_aarch64_instrs_system_hints»,
   .«tsb_aarch64_instrs_system_hints»,
   .«wfe_aarch64_instrs_system_hints»,
   .«wfi_aarch64_instrs_system_hints»,
   .«yield_aarch64_instrs_system_hints»,
   .«dcps1_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps2_aarch64_instrs_system_exceptions_debug_exception»,
   .«dcps3_aarch64_instrs_system_exceptions_debug_exception»,
   .«dmb_aarch64_instrs_system_barriers_dmb»,
   .«dsb_aarch64_instrs_system_barriers_dsb»,
   .«dsb_aarch64_instrs_system_barriers_dsb_nxs»,
   .«hlt_aarch64_instrs_system_exceptions_debug_halt»,
   .«hvc_aarch64_instrs_system_exceptions_runtime_hvc»,
   .«isb_aarch64_instrs_system_barriers_isb»,
   .«mrs_aarch64_instrs_system_register_system»,
   .«msr_reg_aarch64_instrs_system_register_system»,
   .«msr_imm_aarch64_instrs_system_register_cpsr»,
   .«pacia_aarch64_instrs_integer_pac_pacia_hint»,
   .«pacib_aarch64_instrs_integer_pac_pacib_hint»,
   .«sb_aarch64_instrs_system_barriers_sb»,
   .«smc_aarch64_instrs_system_exceptions_runtime_smc»,
   .«svc_aarch64_instrs_system_exceptions_runtime_svc»,
   .«sys_aarch64_instrs_system_sysops»,
   .«sysl_aarch64_instrs_system_sysops»,
   .«sysp_aarch64_instrs_system_sysops_128»,
   .«udf_perm_undef_aarch64_instrs_udf»,
   .«wfet_aarch64_instrs_system_sysinstwithreg_wfet»,
   .«wfit_aarch64_instrs_system_sysinstwithreg_wfit»,
   .«xpac_aarch64_instrs_integer_pac_strip_hint»]

@[expose] def residualBranch : List Form :=
  [.«b_uncond_aarch64_instrs_branch_unconditional_immediate»,
   .«bl_aarch64_instrs_branch_unconditional_immediate»,
   .«b_cond_aarch64_instrs_branch_conditional_cond»,
   .«bc_cond_aarch64_instrs_branch_conditional_hinted»,
   .«blr_aarch64_instrs_branch_unconditional_register»,
   .«blra_aarch64_instrs_branch_unconditional_register»,
   .«br_aarch64_instrs_branch_unconditional_register»,
   .«bra_aarch64_instrs_branch_unconditional_register»,
   .«ret_aarch64_instrs_branch_unconditional_register»,
   .«reta_aarch64_instrs_branch_unconditional_register»,
   .«cbnz_aarch64_instrs_branch_conditional_compare»,
   .«cbz_aarch64_instrs_branch_conditional_compare»,
   .«drps_aarch64_instrs_branch_unconditional_dret»,
   .«eret_aarch64_instrs_branch_unconditional_eret»,
   .«ereta_aarch64_instrs_branch_unconditional_eret»,
   .«tbnz_aarch64_instrs_branch_conditional_test»,
   .«tbz_aarch64_instrs_branch_conditional_test»]

@[expose] def residualStructureLoads : List Form :=
  [.«ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb»,
   .«ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc»,
   .«ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb»,
   .«ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc»,
   .«ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb»,
   .«ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc»,
   .«ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb»,
   .«ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc»,
   .«ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb»,
   .«ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc»,
   .«ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb»,
   .«ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc»,
   .«ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb»,
   .«ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc»,
   .«ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb»,
   .«ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc»,
   .«ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb»,
   .«ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc»,
   .«ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb»,
   .«ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc»]

@[expose] def residualForms : List Form := residualSystem ++ residualBranch ++ residualStructureLoads

/-- Bit `i` is set exactly for the indices in the list. -/
@[expose] def maskOf : List Nat → Nat
  | [] => 0
  | j :: l => maskOf l ||| 2 ^ j

theorem mem_of_testBit_maskOf : ∀ (l : List Nat) (i : Nat), (maskOf l).testBit i = true → i ∈ l
  | [], i, h => by simp [maskOf] at h
  | j :: l, i, h => by
    simp only [maskOf, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | rfl
    · exact List.mem_cons.2 (Or.inr (mem_of_testBit_maskOf l i h))
    · exact List.mem_cons.2 (Or.inl rfl)

-- CORE: one linear pass computes the mask of all 786 constructor indices.
private theorem cover_mask :
    maskOf ((checkedUnion ++ residualForms ++ Forms.unsupported).map Form.ctorIdx) = 2 ^ 786 - 1 := by
  decide +kernel

theorem checkedTable_cover (f : Form) : f ∈ checkedUnion ∨ f ∈ residualForms ∨ f ∈ Forms.unsupported := by
  have hb : (maskOf ((checkedUnion ++ residualForms ++ Forms.unsupported).map Form.ctorIdx)).testBit
      f.ctorIdx = true := by
    rw [cover_mask, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Form.ctorIdx_lt f)
  obtain ⟨g, hg, he⟩ := List.mem_map.1 (mem_of_testBit_maskOf _ _ hb)
  have hgf : g = f := by rw [← Form.ofNat_ctorIdx g, he, Form.ofNat_ctorIdx]
  subst hgf
  simpa only [List.mem_append, or_assoc] using hg

theorem checkedTable (f : Form) (h : f ∉ Forms.unsupported) : f ∈ checkedUnion ∨ f ∈ residualForms :=
  (checkedTable_cover f).imp_right fun r => r.resolve_right h

theorem checkedUnion_length : checkedUnion.length = 705 := by decide +kernel

theorem residualForms_length : residualForms.length = 80 := by decide +kernel

end
end IsaWitness.Std.Cycle.Proof
