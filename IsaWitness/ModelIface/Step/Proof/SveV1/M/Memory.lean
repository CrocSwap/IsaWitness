/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.SyncEndNoDataV3
public import IsaWitness.Cycle.Interface.SveV1.M

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView UserView.CycleExecuteFrames
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
variable [IsaWitness.ModelIface.Step.StepFacts]

source_success_projection_frame tailMemory : (userEndTail : SailM Unit)
    using (fun s : State => (s.mem, s.tags))

theorem endMemory {s t : State} (idle : Register.SPESampleInFlight.get s.regs = false)
    (done : userEnd s = .ok () t) : t.mem = s.mem ∧ t.tags = s.tags := by
  change StepInt.userEnd s = .ok () t at done
  rw [userEnd_split] at done
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle] at done
  exact Prod.mk.inj (tailMemory s () t done)

theorem retiredMemory {s u t : State} (step : StepReady s)
    (pmu : retireEvent s = .ok () u) (done : userEnd u = .ok () t) :
    t.mem = s.mem ∧ t.tags = s.tags := by
  obtain ⟨r, run, mem, tags, _⟩ := Debug.Off.pmu_quiet s step.off step.user PMU_EVENT_INST_RETIRED
  obtain ⟨v, ok, next, _⟩ := pmu_ready_config s step PMU_EVENT_INST_RETIRED
  have hr : r = u := (EStateM.Result.ok.inj (run.symm.trans pmu)).2
  have hv : v = u := (EStateM.Result.ok.inj (ok.symm.trans pmu)).2
  subst r v
  obtain ⟨hm, ht⟩ := endMemory next.off.speIdle done
  exact ⟨hm.trans mem, ht.trans tags⟩

end IsaWitness.Std.SveV1
