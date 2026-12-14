/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.S3ExecSet
public import IsaWitness.ModelIface.Step.Export.S3DataAbort
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- Closed Step supplier available to additive joins outside the signed sink. -/
theorem stepSupplier : Step.StepFacts := by
  haveI : Arch.ArchFacts.Debug.Internal.Off.SpePre.Facts := by
    let h : Arch.ArchFacts.Open.Debug.Internal.Off.SpePre.Facts := inferInstance
    exact ⟨h.spePre_quiet⟩
  haveI : Arch.ArchFacts.Open.Debug.Internal.Off.SpePost.Facts := by
    let h := IsaWitness.Export.S6.spePostFacts
    exact ⟨h.speHooks_off, h.spePost_idle_run⟩
  have arch : Arch.ArchFacts.ForStep := inferInstance
  cases arch
  constructor <;> first | assumption | infer_instance

end IsaWitness.Std.SveV1
