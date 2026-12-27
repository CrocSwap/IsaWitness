/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebCanon
public import IsaWitness.Release.Export.SvebCycleFrame
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunRegAgree
/-!
# IsaWitness.Release.Export.D2049.SvebKit3: D2049 joint witnesses (D2189), batch 3

The rows whose hypotheses are the model-fact classes: `StepFacts` from
`SveV1.stepSupplier`, and the export instance `SveV1Closed.I0` with its closed
`MissingSysValid` instance.
-/
@[expose] public section
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.SveV1Closed
open IsaWitness.Release.Export.TwoRunRegAgree
namespace IsaWitness.Release.Export.D2049.SvebKit3
set_option autoImplicit false
set_option linter.unusedVariables false

theorem w_el0_seeReset : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

theorem w_cfg_of_seeAgree : IsaWitness.ModelIface.Step.StepFacts ∧
    ∃ s t : IsaWitness.Std.State, IsaWitness.Std.Agree
      IsaWitness.Release.Export.S3RebuildCfg.rebuildLocs
      (IsaWitness.Std.Cycle.seeReset s).regs (IsaWitness.Std.Cycle.seeReset t).regs :=
  ⟨IsaWitness.Std.SveV1.stepSupplier, default, default,
    IsaWitness.Release.Export.TwoRunRegAgree.agree_refl _ _⟩

theorem w_canon_eq_full : ∃ (Q : ∀ {α : Type}, IsaWitness.Std.State → IsaWitness.Std.Call α → Prop)
    (V : IsaWitness.Std.Prog → Prop) (I : IsaWitness.Forms.Api.Instance (fun {α} => Q) V),
    I.data = IsaWitness.Forms.Export.data ∧
      IsaWitness.Forms.Export.Inventory.MissingSysValid (fun {α} => Q) V :=
  ⟨@IsaWitness.Std.Cycle.Proof.CensusEncQV2, IsaWitness.Release.Export.FormInventory.quiet,
    IsaWitness.Release.Export.SveV1Closed.I0, IsaWitness.Release.Export.SveV1Closed.hI0,
    IsaWitness.Release.Export.SveV1Closed.missingSysValid⟩

end IsaWitness.Release.Export.D2049.SvebKit3
