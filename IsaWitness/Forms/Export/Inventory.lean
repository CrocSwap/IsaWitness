/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Api
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Forms.System.Missing11
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Cycle.Interface.Vocab

/-!
# [X] Forms canonical S3 inventory & totality export (D886)

Combines `Forms.Export.data` (774 forms) with `Forms.System.Missing11` (the remaining 11 System
forms: `dcps1/2/3`, `wfet`, `wfit`, `sys`, `sysl`, `sysp`, `mrs`, `msr_reg`, `msr_imm`) into
a data-complete 785/785 `Forms.Api.Instance Q V`, providing concrete `canon : InventoryWitnesses`
and proved `canon_total` (`s3Total`) with ZERO `Type`-level OPEN hypotheses.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export.Inventory
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms IsaWitness.Forms.System.Missing11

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

/-- Concrete `FormData` for the 11 System forms currently `none` in `Forms.Export.data`. -/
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

/-- Combined 785/785 `FormData` table: `Forms.Export.data` extended with `missingSysData`. -/
noncomputable def fullData (f : Form) : Option (FormData f) :=
  match Export.data f with
  | some d => some d
  | none => missingSysData f

/-- OPEN (`Prop`-only): `FormValid` for the 11 System forms in `missingSysData`. -/
class MissingSysValid (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop) : Prop where
  valid : ∀ (f : Form) (d : FormData f), missingSysData f = some d → FormValid d Q V

private noncomputable def checkFullTotal (f : Form) : Bool :=
  decide (f ∈ excludedForms) || (fullData f).isSome

private theorem checkFullTotal_all : allForms.all checkFullTotal = true := by
  decide +kernel

/-- **Data totality (785/785)**: every non-excluded form has concrete `FormData` in `fullData`. -/
theorem fullData_total (f : Form) (hex : f ∉ excludedForms) : (fullData f).isSome := by
  have h := List.all_eq_true.1 checkFullTotal_all f (allForms_mem f)
  unfold checkFullTotal at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.resolve_left hex

/-- The complete 785/785 `Forms.Api.Instance Q V` from `I` (`I.data = Export.data`) +
`MissingSysValid Q V`. -/
noncomputable def fullInstance {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : Api.Instance Q V) (hdata : I.data = Export.data) [hSys : MissingSysValid Q V] :
    Api.Instance Q V where
  data := fullData
  valid f d hd := by
    unfold fullData at hd
    split at hd
    · rename_i d0 hd0
      cases hd
      exact I.valid f d (by rw [hdata]; exact hd0)
    · exact hSys.valid f d hd

/-- The canonical S3 inventory (`canon`, 785/785 concrete `FormData`, zero `Type`-level OPEN). -/
noncomputable def canon {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : Api.Instance Q V) (hdata : I.data = Export.data) [MissingSysValid Q V] :
    InventoryWitnesses :=
  (fullInstance I hdata).inventory

/-- **Totality (`s3Total`)**: `canon I hdata` witnesses every form outside `excludedForms`. -/
theorem canon_total {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (I : Api.Instance Q V) (hdata : I.data = Export.data) [MissingSysValid Q V] :
    ∀ f, f ∉ excludedForms → (canon I hdata f).isSome := by
  intro f hex
  unfold canon Api.Instance.inventory fullInstance
  dsimp only
  have hsome := fullData_total f hex
  split
  · rfl
  · rename_i h; simp [h] at hsome

end

end IsaWitness.Forms.Export.Inventory
