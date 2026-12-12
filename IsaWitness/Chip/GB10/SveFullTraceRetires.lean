/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWordRetires
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.Ld1bBrFaultEvents
public import IsaWitness.Chip.GB10.Ld1bBiFaultEvents
public import IsaWitness.Chip.GB10.St1bBiFaultEvents
public import IsaWitness.Chip.GB10.St1bBrStrictFault
public import IsaWitness.Chip.GB10.SvePatternNext
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_full_trace_retires {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (final.regs.PSTATE.EL ≠ EL0 → (dataVATraceV3 (eventDelta s final)).length < 16) ∧
    ((dataVATraceV3 (eventDelta s final)).length = 16 →
      final.regs.PSTATE.EL = EL0 ∧ cycleA64Word s = some w ∧ final.regs._PC = s.regs._PC + 4#64 ∧
      ∃ drawn sF sX t u, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final) := by
  suffices strict : final.regs.PSTATE.EL ≠ EL0 → (dataVATraceV3 (eventDelta s final)).length < 16 by
    refine ⟨strict, fun full => ?_⟩
    have user : final.regs.PSTATE.EL = EL0 := by
      apply Classical.byContradiction
      intro ne
      exact (Nat.ne_of_lt (strict ne)) full
    obtain ⟨obs,drawn,f,x,reach,_,t,u,dec,pmu,fin⟩ :=
      gb10_sve_word_retires H matched aligned view p hp hit ok user
    exact ⟨user,obs,gb10_sve_pattern_next H matched aligned view p hp hit ok user,
      drawn,f,x,t,u,reach,dec,pmu,fin⟩
  intro above
  by_cases empty : dataVATraceV3 (eventDelta s final) = []
  · rw [empty]; decide
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exact (gb10_ld1bBr_fault_events H matched aligned view host wb hit ok above).2.1
  · exact (gb10_ld1bBi_fault_events H matched aligned view host wb hit ok above).2.1
  · exact gb10_st1bBr_strict_fault H matched host wb aligned view hit ok above
  · exact (gb10_st1bBi_fault_events H matched aligned view host wb hit ok above).2.1

end IsaWitness.Chip.GB10
end
