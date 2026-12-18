/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.T3NEvents

public section
namespace IsaWitness.Release.Export.D2049.T3NEventsW
open Sail IsaWitness.Release.Export.T3NLaunch

/-- Joint witness for the event bound, using the first launch instruction. -/
theorem w_events {real : Type} [SailReal real] [SailReal.Laws real] :
    ∃ s t, Step real s t := by
  obtain ⟨u,_,_,h,_⟩ := launchSteps real
  exact ⟨launch,u,h⟩

end IsaWitness.Release.Export.D2049.T3NEventsW
