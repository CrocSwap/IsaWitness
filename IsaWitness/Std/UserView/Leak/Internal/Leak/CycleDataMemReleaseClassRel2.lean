/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemReleaseClass
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemReleaseClass
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemReleaseRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleDataMemReleaseRel2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FormClass
import all IsaWitness.Std.UserView.Leak.Internal.Leak.FormClassTable
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part00
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part01
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part02
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part03
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part04
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part05
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part06
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part07
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part08
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part09
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part10
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part11
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part12
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part13
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part14

namespace IsaWitness.Std.Leak.Rel2
open IsaWitness.Std IsaWitness.Std.UserView

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

private abbrev hasExplicitDataMemShape (entry : Σ form : Form,
    { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true }) : Bool :=
  (classifyForm entry.2.val).eventShape == .explicitDataMem

private theorem part00Covered :
    (projectionInputs00.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part01Covered :
    (projectionInputs01.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part02Covered :
    (projectionInputs02.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part03Covered :
    (projectionInputs03.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part04Covered :
    (projectionInputs04.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part05Covered :
    (projectionInputs05.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part06Covered :
    (projectionInputs06.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part07Covered :
    (projectionInputs07.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part08Covered :
    (projectionInputs08.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part09Covered :
    (projectionInputs09.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part10Covered :
    (projectionInputs10.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part11Covered :
    (projectionInputs11.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part12Covered :
    (projectionInputs12.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part13Covered :
    (projectionInputs13.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem part14Covered :
    (projectionInputs14.filter hasExplicitDataMemShape).all (fun entry => dataMemCycleCertifiedForms.contains entry.1.name) = true := by
  rfl

private theorem dataMemCycleCertified_of_releaseClass
    {entry : Σ form : Form,
      { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true }}
    (release : entry ∈ releaseFormInputs)
    (shape : (classifyForm entry.2.val).eventShape = .explicitDataMem) :
    entry.1.name ∈ dataMemCycleCertifiedForms := by
  have allCovered :
      (releaseFormInputs.filter hasExplicitDataMemShape).all (fun row => dataMemCycleCertifiedForms.contains row.1.name) = true := by
    simp only [releaseFormInputs_eq, List.filter_append, List.all_append,
      part00Covered, part01Covered, part02Covered, part03Covered, part04Covered, part05Covered, part06Covered, part07Covered, part08Covered, part09Covered, part10Covered, part11Covered, part12Covered, part13Covered, part14Covered, Bool.and_self]
  have filtered : entry ∈ releaseFormInputs.filter hasExplicitDataMemShape :=
    List.mem_filter.mpr ⟨release, by simp [hasExplicitDataMemShape, shape]⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp allCovered entry filtered)

/-- Select the certified step proof using the release entry's classified event shape. -/
public theorem dataMemFormStepSound_of_releaseClass
    {entry : Σ form : Form,
      { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true }}
    (release : entry ∈ releaseFormInputs)
    (shape : (classifyForm entry.2.val).eventShape = .explicitDataMem) :
    FormStepSoundOnV2 (classifyForm entry.2.val) entry.2.val
      (fun fields s₁ s₂ => dataMemFormEntry entry.1 (entry.2.val.spec.encode fields) s₁ s₂) :=
  dataMemCycleCertified_lookup entry release (dataMemCycleCertified_of_releaseClass release shape)

private theorem adcReleaseEntry_isOutsideExplicitDataMem :
    projectionInputs00.head?.map hasExplicitDataMemShape = some false ∧
    dataMemCycleCertifiedForms.contains
      "decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry" = false := by
  exact ⟨rfl, rfl⟩


end IsaWitness.Std.Leak.Rel2
