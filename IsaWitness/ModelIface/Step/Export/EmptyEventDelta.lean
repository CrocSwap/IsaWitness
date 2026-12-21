/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.UserDcZva.ZeroPhysV3Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroPhysV3

namespace IsaWitness.ModelIface.Step.Export.EmptyEventDelta
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false

public theorem emptyDelta {s t : State} (eq : t.events = s.events) :
    EventsPrefixZva s t ∧ NoSveDataZva s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have empty : eventDelta s t = [] :=
    by simp [eventDelta, eq]
  refine ⟨⟨[], by simp [eq]⟩, ?_, ?_⟩
  · simp [NoSveDataZva, empty]
  · rw [empty]; rfl

end IsaWitness.ModelIface.Step.Export.EmptyEventDelta
