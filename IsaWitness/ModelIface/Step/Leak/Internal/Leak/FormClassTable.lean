/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.FormClass
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.FormClass
import IsaWitness.ModelIface.Step.UserView.ReleaseProjection
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-!
# `IsaWitness.Std.UserView.Leak.Internal.Leak.FormClassTable`: Checked per-form dependence table
    over all 235 admitted EL0 forms

100% derived from `projectionInputs00..14` (`IsaWitness.Std.UserView.UserView.ReleaseProjection`)
    and
`IsaWitness.Std.Leak.classifyForm` — zero hand-written per-form rows, zero chip-family dependencies.
-/

namespace IsaWitness.Std.Leak

open IsaWitness.Std IsaWitness.Std.UserView

set_option autoImplicit false

/-- The exact witness entries used to generate release classifications. -/
noncomputable def releaseFormInputs : List (Σ form : Form,
    { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true }) :=
  projectionInputs00 ++ projectionInputs01 ++ projectionInputs02 ++ projectionInputs03 ++
  projectionInputs04 ++ projectionInputs05 ++ projectionInputs06 ++ projectionInputs07 ++
  projectionInputs08 ++ projectionInputs09 ++ projectionInputs10 ++ projectionInputs11 ++
  projectionInputs12 ++ projectionInputs13 ++ projectionInputs14

/-- The projection parts, in their canonical order. -/
theorem releaseFormInputs_eq :
    releaseFormInputs =
    projectionInputs00 ++ projectionInputs01 ++ projectionInputs02 ++ projectionInputs03 ++
    projectionInputs04 ++ projectionInputs05 ++ projectionInputs06 ++ projectionInputs07 ++
    projectionInputs08 ++ projectionInputs09 ++ projectionInputs10 ++ projectionInputs11 ++
    projectionInputs12 ++ projectionInputs13 ++ projectionInputs14 := by
  unfold releaseFormInputs
  rfl

/-- The generated per-form dependence classification table across all 235 admitted EL0 forms. -/
noncomputable def releaseFormClassTable : List FormClassRow :=
  releaseFormInputs.map fun entry => classifyForm entry.2.val

theorem releaseFormInputs_forms :
    releaseFormInputs.map Sigma.fst = releaseProjectionForms := by
  simp only [releaseFormInputs, List.map_append,
    projectionInputs00_forms, projectionInputs01_forms, projectionInputs02_forms,
    projectionInputs03_forms, projectionInputs04_forms, projectionInputs05_forms,
    projectionInputs06_forms, projectionInputs07_forms, projectionInputs08_forms,
    projectionInputs09_forms, projectionInputs10_forms, projectionInputs11_forms,
    projectionInputs12_forms, projectionInputs13_forms, projectionInputs14_forms,
    releaseProjectionForms]
  rfl

/-- Resolve a released form to its original projection entry. -/
theorem releaseFormInputs_lookup (form : Form) (inRelease : form ∈ releaseProjectionForms) :
    ∃ entry ∈ releaseFormInputs, entry.1 = form := by
  rw [← releaseFormInputs_forms] at inRelease
  exact List.mem_map.mp inRelease

theorem releaseFormClassTable_classify_mem (entry : _)
    (admitted : entry ∈ releaseFormInputs) :
    classifyForm entry.2.val ∈ releaseFormClassTable :=
  List.mem_map.mpr ⟨entry, admitted, rfl⟩

/-- Exact coverage: `releaseFormClassTable` has one row per form in `releaseProjectionForms`,
in the exact canonical order. -/
theorem releaseFormClassTable_forms :
    releaseFormClassTable.map FormClassRow.form = releaseProjectionForms := by
  unfold releaseFormClassTable
  rw [List.map_map]
  have hcomp : (FormClassRow.form ∘ fun entry : Σ form : Form,
      { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true } =>
        classifyForm entry.2.val) = Sigma.fst := by
    funext ⟨form, w⟩
    rfl
  rw [hcomp]
  exact releaseFormInputs_forms

/-- Form-by-form lookup theorem consumable by the paired-cycle proof (`UserCycleLeakDetermined`):
every admitted EL0 form has a generated `FormClassRow` tied to its kernel-checked `FormWitness`,
with automatic `FormClassSound` for every `.pureNoEvents` or `.pureEntryGuardOnly` form
(discharging 130/235 admitted EL0 forms immediately). -/
theorem releaseFormClassTable_lookup (form : Form) (inRelease : form ∈ releaseProjectionForms) :
    ∃ row ∈ releaseFormClassTable,
      row.form = form ∧
      ∃ W : FormWitness form,
        row = classifyForm W ∧
        (row.eventShape = .pureNoEvents ∨ row.eventShape = .pureEntryGuardOnly →
          FormClassSound row W) := by
  obtain ⟨entry, hmem, heq⟩ := releaseFormInputs_lookup form inRelease
  rcases entry with ⟨f, w⟩
  dsimp only at heq; subst heq
  refine ⟨classifyForm w.val, releaseFormClassTable_classify_mem ⟨f, w⟩ hmem, rfl, w.val, rfl, ?_⟩
  exact pureOrEntryGuard_formClassSound w.val


end IsaWitness.Std.Leak
end
