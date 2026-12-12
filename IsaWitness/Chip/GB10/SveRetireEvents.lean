/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveReachEvents
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The fetched cycle and the execution segment have identical ordered data
addresses when execution retires through the PMU and userEnd. -/
public theorem sve_retire_events {s sF sX z u final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32} (H : SveFetchHyp s c acc)
    (reach : ReachExec s sF sX drawn w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (body : EventsPrefix sX z) (step : StepReady z)
    (pmu : PMUEvent PMU_EVENT_INST_RETIRED z = .ok () u) (done : userEnd u = .ok () final) :
    EventsPrefix s final ∧ dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) := by
  obtain ⟨pre,left⟩ := sve_reach_events H reach host aligned view
  obtain ⟨post,_,right⟩ := IsaWitness.Std.Cycle.Proof.noDataV3_of_events_eq
    (IsaWitness.Std.Cycle.Proof.retire_events step pmu done)
  refine ⟨(pre.trans body).trans post,?_⟩
  rw [(pre.trans body).eventDelta_append post,pre.eventDelta_append body,
    dataVATraceV3_append,dataVATraceV3_append,left,right,List.append_nil,List.nil_append]

end IsaWitness.Chip.GB10
