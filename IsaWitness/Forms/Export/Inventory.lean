/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Api
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Cycle.Interface.Vocab

/-!
# [X] Forms canonical S3 inventory & totality export (D886)

Provides the concrete `canon : InventoryWitnesses` and `canon_total` (`s3Total`) for
`Release.card_of_exports` from any `Forms.Api.Instance Q V` over `Forms.Export.data`
(774/785 non-excluded forms) plus the 11-form `MissingSysWitnesses` OPEN class
(`dcps1/2/3`, `mrs`, `msr_reg`, `msr_imm`, `sys`, `sysl`, `sysp`, `wfet`, `wfit`).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export.Inventory
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms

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

@[expose] public section

/-- The 11 System forms currently `none` in `Forms.Export.data`. -/
def missingSysForms : List Form :=
  [.dcps1_aarch64_instrs_system_exceptions_debug_exception,
   .dcps2_aarch64_instrs_system_exceptions_debug_exception,
   .dcps3_aarch64_instrs_system_exceptions_debug_exception,
   .mrs_aarch64_instrs_system_register_system,
   .msr_reg_aarch64_instrs_system_register_system,
   .msr_imm_aarch64_instrs_system_register_cpsr,
   .sys_aarch64_instrs_system_sysops,
   .sysl_aarch64_instrs_system_sysops,
   .sysp_aarch64_instrs_system_sysops_128,
   .wfet_aarch64_instrs_system_sysinstwithreg_wfet,
   .wfit_aarch64_instrs_system_sysinstwithreg_wfit]

/-- OPEN: witnesses for the 11 System forms not yet in `Forms.Export.data`. -/
class MissingSysWitnesses : Type 1 where
  witness : ∀ (f : Form), f ∈ missingSysForms → FormWitness f

private noncomputable def checkTotal (f : Form) : Bool :=
  decide (f ∈ excludedForms) || decide (f ∈ missingSysForms) || (Export.data f).isSome

private theorem checkTotal_all : allForms.all checkTotal = true := by
  decide +kernel

/-- Every form outside `excludedForms` and `missingSysForms` (774/785) has data in
`Forms.Export.data`. -/
theorem export_data_complete (f : Form) (hex : f ∉ excludedForms)
    (hsys : f ∉ missingSysForms) : (Export.data f).isSome := by
  have h := List.all_eq_true.1 checkTotal_all f (allForms_mem f)
  unfold checkTotal at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h1 | h2) | h3
  · exact absurd h1 hex
  · exact absurd h2 hsys
  · exact h3

/-- The canonical S3 inventory (`canon`) from a `Forms.Api.Instance` + `MissingSysWitnesses`. -/
noncomputable def canon {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : Api.Instance Q V) [hSys : MissingSysWitnesses] : InventoryWitnesses :=
  fun f =>
    if hf : f ∈ missingSysForms then some (hSys.witness f hf)
    else I.inventory f

/-- **Totality (`s3Total`)**: `canon I` witnesses every form outside `excludedForms` whenever
`I.data = Export.data` (`rfl` for `Forms.Export.instance`). -/
theorem canon_total {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : Api.Instance Q V) (hdata : I.data = Export.data) [hSys : MissingSysWitnesses] :
    ∀ f, f ∉ excludedForms → (canon I f).isSome := by
  intro f hex
  unfold canon
  by_cases hsys : f ∈ missingSysForms
  · simp [hsys]
  · simp only [hsys, ↓reduceDIte, Api.Instance.inventory]
    have hsome : (I.data f).isSome := by rw [hdata]; exact export_data_complete f hex hsys
    split
    · rfl
    · rename_i h; simp [h] at hsome

end

end IsaWitness.Forms.Export.Inventory
