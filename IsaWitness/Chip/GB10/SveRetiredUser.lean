/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogueLevel
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.CycleExecuteFrames IsaWitness.Std.Kit.Core.ObservationFrame
set_option autoImplicit false

/-- The successful branch of SveRetireOrTaken ends at user level. -/
theorem sve_retired_user {decode : SailM Unit} {sX t u final : State}
    (out : DecoderOutcome decode sX) (dec : decode sX = .ok () t)
    (pmu : PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u)
    (done : userEnd u = .ok () final) : final.regs.PSTATE.EL = EL0 := by
  have ready := out.2.2
  rw [dec,cycleOutcomeReady_ok_iff] at ready
  obtain ⟨v,event,step,_⟩ := pmu_ready_config t ready.1 PMU_EVENT_INST_RETIRED
  rw [pmu] at event
  cases event
  have level := userEnd_preservesEL u
  rw [done] at level
  exact level.trans step.user.el0

end IsaWitness.Chip.GB10
end
