/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCountEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
set_option autoImplicit false

/-- A count word preempted by an interrupt or retired at EL0 has no
data addresses. The observer identifies which path was taken. -/
theorem gb10_sve_count_cycle_events {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& cntb.mask = cntb.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (path : cycleA64Word s = none ∨ final.regs.PSTATE.EL = EL0) :
    EventsPrefix s final ∧ dataVATraceV3 (eventDelta s final) = [] ∧
    ((cycleA64Word s = none ∧ final.regs.PSTATE.EL ≠ EL0) ∨
     (cycleA64Word s = some w ∧ final.regs.PSTATE.EL = EL0)) := by
  rcases path with absent | user
  · obtain ⟨pre,_,quiet⟩ := gb10_sve_interrupt_events H matched aligned view ok absent
    exact ⟨pre,quiet,.inl ⟨absent,(gb10_sve_stage_one_preempt H matched aligned view ok absent).1⟩⟩
  · obtain ⟨obs,pre,quiet⟩ := gb10_sve_count_events H matched host aligned view hit ok user
    exact ⟨pre,quiet,.inr ⟨obs,user⟩⟩

end IsaWitness.Chip.GB10
end
