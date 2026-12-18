/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Mem
@[expose] public section
open IsaWitness.Forms.Impl
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export

theorem cases_strh : ∃ ks, Forms.LoadStore.StrhImmU.data.cases =
    BtiStep.cases Forms.LoadStore.StrhImmU.execSpec Forms.LoadStore.StrhImmU.form.seeIndex ks :=
  ⟨_, rfl⟩


end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
