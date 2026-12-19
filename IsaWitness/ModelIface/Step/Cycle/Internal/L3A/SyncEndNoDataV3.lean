/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleBtt
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleEpilogue
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.NoDataV3
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.StepInt
open IsaWitness.Std.Cycle IsaWitness.Std.Leak IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.ModelIface.Step.Leak.L3A

namespace IsaWitness.ModelIface.Step.Cycle.L3A
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
variable [IsaWitness.ModelIface.Step.StepFacts]

source_success_projection_frame tail_events : (userEndTail : SailM Unit)
    using (fun s : State => s.events)

theorem userEnd_events {s t : State} (idle : Register.SPESampleInFlight.get s.regs = false)
    (h : StepInt.userEnd s = .ok () t) : t.events = s.events := by
  rw [userEnd_split] at h
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle] at h
  exact tail_events s () t h

theorem syncEnd_noDataV3 {s t : State} (h : SyncEnd s t) (ready : StepInt.CycleEpilogueReady s) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] :=
  noDataV3_of_events_eq (userEnd_events ((cycleEpilogueReady_iff s).1 ready).1 h.1)

theorem retire_noDataV3 {s m t : State} (step : StepReady s)
    (hp : (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) s = .ok () m)
    (he : StepInt.userEnd m = .ok () t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  obtain ⟨u, hu, -, -, hev, -, -⟩ := Debug.Off.pmu_quiet s step.off step.user PMU_EVENT_INST_RETIRED
  obtain ⟨v, hv, ready, -⟩ := pmu_ready_config s step PMU_EVENT_INST_RETIRED
  have eu : u = m := (EStateM.Result.ok.inj (hu.symm.trans hp)).2
  have ev : v = m := (EStateM.Result.ok.inj (hv.symm.trans hp)).2
  subst u
  subst v
  exact noDataV3_of_events_eq ((userEnd_events ready.off.speIdle he).trans hev)

end IsaWitness.ModelIface.Step.Cycle.L3A
