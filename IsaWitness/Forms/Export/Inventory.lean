/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Api
public import IsaWitness.Forms.Table.Data
public import IsaWitness.Forms.System.Missing11
public import IsaWitness.Forms.System.Missing11Valid
public import IsaWitness.Forms.System.Missing11Extra
public import IsaWitness.Forms.System.Missing11S3
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Cycle.Interface.Vocab

/-!
# [X] Forms canonical S3 inventory & totality export (D886/D899)

Combines `Forms.Export.data` (774 forms) with `Forms.System.Missing11` (the remaining 11 System
forms: `dcps1/2/3`, `wfet`, `wfit`, `sys`, `sysl`, `sysp`, `mrs`, `msr_reg`, `msr_imm`) into
a data-complete 785/785 `Forms.Api.Instance Q V`, providing concrete `canon : InventoryWitnesses`
and proved `canon_total` (`s3Total`) with ZERO `Type`-level OPEN hypotheses.

15 of 18 `FormValid` fields for the 11 forms are proved in `Missing11Valid` + `Missing11Extra`;
`MissingSysValid Q V` carries only the remaining 3 (`step`, `callArgs_ok`, `viewQuiet_ok`).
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

/-- OPEN (`Prop`-only): remaining 3 `FormValid` fields for the 11 System forms in
`missingSysData` (`step`, `callArgs_ok`, `viewQuiet_ok`); the other 15 fields are proved. -/
class MissingSysValid (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop) : Prop where
  step : ∀ (f : Form) (d : FormData f), missingSysData f = some d → d.Step
  callArgs_ok : ∀ (f : Form) (d : FormData f), missingSysData f = some d →
    d.AllProgs (·.CallArgs Q (fun _ => True))
  viewQuiet_ok : ∀ (f : Form) (d : FormData f), missingSysData f = some d → d.AllProgs V


/-- OPEN (`Prop`-only): only the `step` theorem for the 11 System forms in `missingSysData`
(all other 17 `FormValid` fields are proved for S3 V2). -/
class MissingSysStep : Prop where
  step : ∀ (f : Form) (d : FormData f), missingSysData f = some d → d.Step

private theorem missingSys_s3 (f : Form) (d : FormData f) (hd : missingSysData f = some d) :
    S3Valid d :=
  match f, d, hd with
  | .dcps1_aarch64_instrs_system_exceptions_debug_exception, _, rfl => Dcps1.s3_ok
  | .dcps2_aarch64_instrs_system_exceptions_debug_exception, _, rfl => Dcps2.s3_ok
  | .dcps3_aarch64_instrs_system_exceptions_debug_exception, _, rfl => Dcps3.s3_ok
  | .wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, rfl => Wfet.s3_ok
  | .wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, rfl => Wfit.s3_ok
  | .sys_aarch64_instrs_system_sysops, _, rfl => Sys.s3_ok
  | .sysl_aarch64_instrs_system_sysops, _, rfl => Sysl.s3_ok
  | .sysp_aarch64_instrs_system_sysops_128, _, rfl => Sysp.s3_ok
  | .mrs_aarch64_instrs_system_register_system, _, rfl => Mrs.s3_ok
  | .msr_reg_aarch64_instrs_system_register_system, _, rfl => Msr.s3_ok
  | .msr_imm_aarch64_instrs_system_register_cpsr, _, rfl => MsrImmediate.s3_ok

/-- `viewQuiet_ok` for S3 V2 across all 11 forms in `missingSysData`. -/
theorem missingSys_viewQuiet_ok (f : Form) (d : FormData f) (hd : missingSysData f = some d) :
    d.AllProgs S3ViewQuiet :=
  (missingSys_s3 f d hd).viewQuiet_ok

/-- `callArgs_ok` for `@CensusEncQV2` across all 11 forms in `missingSysData`. -/
theorem missingSys_callArgs_ok (f : Form) (d : FormData f) (hd : missingSysData f = some d) :
    d.AllProgs (·.CallArgs @IsaWitness.Std.Cycle.Proof.CensusEncQV2 (fun _ => True)) :=
  (missingSys_s3 f d hd).callArgs_ok

/-- At S3 V2 (`@CensusEncQV2`, `S3ViewQuiet`), `MissingSysValid` reduces to `MissingSysStep`. -/
instance [h : MissingSysStep] :
    MissingSysValid @IsaWitness.Std.Cycle.Proof.CensusEncQV2 S3ViewQuiet where
  step := h.step
  callArgs_ok := missingSys_callArgs_ok
  viewQuiet_ok := missingSys_viewQuiet_ok

private theorem missingSys_valid {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    [hSys : MissingSysValid Q V] (f : Form) (d : FormData f) (hd : missingSysData f = some d) :
    FormValid d Q V :=
  let mk {f : Form} {d : FormData f} (hs : StructuralValid d) (he : ExtraValid d)
      (hd : missingSysData f = some d) : FormValid d Q V :=
    { encode_mask := he.encode_mask
      encode_inj := he.encode_inj
      encode_onto := he.encode_onto
      sat := he.sat
      covers := hs.covers
      reads_ok := he.reads_ok
      lawful_fp := hs.lawful_fp
      step := hSys.step f d hd
      writes_ok := hs.writes_ok
      calls_ok := hs.calls_ok
      choices_ok := hs.choices_ok
      raises_ok := hs.raises_ok
      raiseKinds_ok := hs.raiseKinds_ok
      invisible_sub := hs.invisible_sub
      drawsSafe_ok := hs.drawsSafe_ok
      callArgs_ok := hSys.callArgs_ok f d hd
      viewQuiet_ok := hSys.viewQuiet_ok f d hd
      framesOk := hs.framesOk }
  match f, d, hd with
  | .dcps1_aarch64_instrs_system_exceptions_debug_exception, _, rfl =>
    mk Dcps1.structural_ok Dcps1.extra_ok rfl
  | .dcps2_aarch64_instrs_system_exceptions_debug_exception, _, rfl =>
    mk Dcps2.structural_ok Dcps2.extra_ok rfl
  | .dcps3_aarch64_instrs_system_exceptions_debug_exception, _, rfl =>
    mk Dcps3.structural_ok Dcps3.extra_ok rfl
  | .wfet_aarch64_instrs_system_sysinstwithreg_wfet, _, rfl =>
    mk Wfet.structural_ok Wfet.extra_ok rfl
  | .wfit_aarch64_instrs_system_sysinstwithreg_wfit, _, rfl =>
    mk Wfit.structural_ok Wfit.extra_ok rfl
  | .sys_aarch64_instrs_system_sysops, _, rfl =>
    mk Sys.structural_ok Sys.extra_ok rfl
  | .sysl_aarch64_instrs_system_sysops, _, rfl =>
    mk Sysl.structural_ok Sysl.extra_ok rfl
  | .sysp_aarch64_instrs_system_sysops_128, _, rfl =>
    mk Sysp.structural_ok Sysp.extra_ok rfl
  | .mrs_aarch64_instrs_system_register_system, _, rfl =>
    mk Mrs.structural_ok Mrs.extra_ok rfl
  | .msr_reg_aarch64_instrs_system_register_system, _, rfl =>
    mk Msr.structural_ok Msr.extra_ok rfl
  | .msr_imm_aarch64_instrs_system_register_cpsr, _, rfl =>
    mk MsrImmediate.structural_ok MsrImmediate.extra_ok rfl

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
    (I : Api.Instance Q V) (hdata : I.data = Export.data) [MissingSysValid Q V] :
    Api.Instance Q V where
  data := fullData
  valid f d hd := by
    unfold fullData at hd
    split at hd
    · rename_i d0 hd0
      cases hd
      exact I.valid f d (by rw [hdata]; exact hd0)
    · exact missingSys_valid f d hd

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
