/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Forms.Table.CensusDataDefs
public import IsaWitness.Forms.System.Missing11

/-!
# Pure `FormData` SEE-freedom and no-query checks over all 785 forms (D989)

Proves via `decide +kernel` over all 785/785 forms (`Export.data` + `Missing11`, definitionally
equal to `Forms.Export.Inventory.fullData`):
1. `all_noQuery`: EVERY form has `CallKind.query ∉ d.calls`.
2. `nonRaiser_raiseKinds_seeFree`: every form outside the 18 `seeRaiserForms18` (the 14
   `SeeRetry.seeRaiserForms` + the 4 `SimdScaled{To,From}Fixed.*Scalar` forms whose `FormData`
   includes `RaiseKind.see`) has `d.raiseKinds ⊆ seeFreeKinds`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.System.Missing11

@[expose] public section

/-- The 11 System forms in `Missing11` (identical by `rfl` to `Inventory.missingSysData`). -/
noncomputable def missingSysData : (f : Form) → Option (FormData f)
  | .dcps1_aarch64_instrs_system_exceptions_debug_exception => some Dcps1.data
  | .dcps2_aarch64_instrs_system_exceptions_debug_exception => some Dcps2.data
  | .dcps3_aarch64_instrs_system_exceptions_debug_exception => some Dcps3.data
  | .wfet_aarch64_instrs_system_sysinstwithreg_wfet => some Wfet.data
  | .wfit_aarch64_instrs_system_sysinstwithreg_wfit => some Wfit.data
  | .sys_aarch64_instrs_system_sysops => some Sys.data
  | .sysl_aarch64_instrs_system_sysops => some Sysl.data
  | .sysp_aarch64_instrs_system_sysops_128 => some Sysp.data
  | .mrs_aarch64_instrs_system_register_system => some Mrs.data
  | .msr_reg_aarch64_instrs_system_register_system => some Msr.data
  | .msr_imm_aarch64_instrs_system_register_cpsr => some MsrImmediate.data
  | _ => none

/-- All 785 concrete `FormData` entries (`Export.data` + `missingSysData`, identical by `rfl` to
`Forms.Export.Inventory.fullData`). -/
noncomputable def fullData (f : Form) : Option (FormData f) :=
  match Export.data f with
  | some d => some d
  | none => missingSysData f

/-- The 18 forms in `fullData` whose `FormData.raiseKinds` includes `RaiseKind.see` (the 14
`SeeRetry.seeRaiserForms` plus the 4 `SimdScaled{To,From}Fixed.*Scalar` forms). -/
def seeRaiserForms18 : List Form :=
  [.autia_aarch64_instrs_integer_pac_autia_hint,
   .autib_aarch64_instrs_integer_pac_autib_hint,
   .hint_aarch64_instrs_system_hints,
   .fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd,
   .fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_simd,
   .fcvtzs_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd,
   .fcvtzu_advsimd_fix_aarch64_instrs_vector_shift_conv_float_sisd,
   .msr_imm_aarch64_instrs_system_register_cpsr,
   .pacia_aarch64_instrs_integer_pac_pacia_hint,
   .pacib_aarch64_instrs_integer_pac_pacib_hint,
   .rshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_logical,
   .scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd,
   .ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_simd,
   .scvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd,
   .ucvtf_advsimd_fix_aarch64_instrs_vector_shift_conv_int_sisd,
   .sqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
   .uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
   .sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd]

/-- The raise kinds without `.see` (identical by `rfl` to `Cycle.Proof.CensusSee.seeFreeKinds`). -/
abbrev seeFreeKinds : List RaiseKind := [.undefined, .exceptionTaken, .unpredictable]

end

private theorem allForms_mem (f : Form) : f ∈ allForms := by
  have hlt : f.ctorIdx < 786 := by cases f <;> decide
  have hmap : allForms.map Form.ctorIdx = List.range 786 := by decide +kernel
  have h : f.ctorIdx ∈ allForms.map Form.ctorIdx := hmap ▸ List.mem_range.2 hlt
  obtain ⟨g, hg, heq⟩ := List.mem_map.1 h
  have : g = f := by
    have h1 := Form.ofNat_ctorIdx g
    have h2 := Form.ofNat_ctorIdx f
    rw [heq] at h1
    exact h1.symm.trans h2
  exact this ▸ hg

private noncomputable def checkSeeCleanData (f : Form) : Bool :=
  match fullData f with
  | none => true
  | some d =>
    (decide (f ∈ seeRaiserForms18) || d.raiseKinds.all (fun k => decide (k ∈ seeFreeKinds))) &&
    !decide (CallKind.query ∈ d.calls)

private theorem checkSeeCleanData_all : allForms.all checkSeeCleanData = true := by
  decide +kernel

public section

/-- Every non-raiser form in `fullData` has `d.raiseKinds ⊆ seeFreeKinds`. -/
theorem nonRaiser_raiseKinds_seeFree (f : Form) (d : FormData f) (hd : fullData f = some d)
    (hNR : f ∉ seeRaiserForms18) : ∀ k ∈ d.raiseKinds, k ∈ seeFreeKinds := by
  have h := List.all_eq_true.1 checkSeeCleanData_all f (allForms_mem f)
  unfold checkSeeCleanData at h
  rw [hd] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact (h.1.resolve_left hNR)

/-- Every form in `fullData` has `CallKind.query ∉ d.calls`. -/
theorem all_noQuery (f : Form) (d : FormData f) (hd : fullData f = some d) :
    CallKind.query ∉ d.calls := by
  have h := List.all_eq_true.1 checkSeeCleanData_all f (allForms_mem f)
  unfold checkSeeCleanData at h
  rw [hd] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact h.2

end

end IsaWitness.Forms.Table.SeeCleanData
