/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePatternFootprint
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.SveRegisterEvents
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveWordCycle
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveUndefinedEvents
public import IsaWitness.Chip.GB10.SveLateEvents
public import IsaWitness.Chip.GB10.SveTakenReady
public import IsaWitness.Chip.GB10.SveStageOneOutcome
public import IsaWitness.Std.UserView.Leak.DecodeExecuteA64EventsPrefix
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

/-- Register-only SVE operations produce an empty ordered data trace
through every exit. Memory reflects only the instruction fetch, if any. -/
theorem gb10_sve_register_cycle_events {real : Type} [SailReal real]
    {w : BitVec 32} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (reg : p.key = whileloKey ∨ p.key = cntbKey ∨ p.key = dupKey ∨ p.key = ptrueKey) :
    ∃ final, (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
      BttNotReset final.regs ∧ EventsPrefix s final ∧ dataVATraceV3 (eventDelta s final) = [] ∧
      ((cycleA64Word s = none ∧ final.mem = s.mem) ∨
       (cycleA64Word s = some w ∧ ∃ pa u,
        Translate.okResult (Translate.translate c (Translate.memOf s) fetchAccess s.regs._PC) =
          some (pa,u) ∧ final.mem = Translate.applyUpdate c.ee s.mem u)) := by
  have excl : ¬ (p.key = ld1bBrKey ∨ p.key = ld1bBiKey ∨ p.key = st1bBrKey ∨ p.key = st1bBiKey) := by
    rcases reg with h | h | h | h <;> rw [h] <;> decide +kernel
  obtain ⟨final,ok,kept,pre,path⟩ := gb10_sve_cycle_events (real := real) H matched host aligned view p hp hit
  refine ⟨final,ok,kept,pre,?_,?_⟩
  · apply Classical.byContradiction
    intro data
    exact excl (gb10_sve_data_observed H matched host aligned view p hp hit ok data).2.2.1
  rcases path with ⟨absent,_⟩ | ⟨obs,_⟩
  · exact .inl ⟨absent,sve_preempt_memory H matched aligned view ok absent⟩
  obtain ⟨pa,u,tr,changed⟩ := gb10_sve_pattern_footprint H matched aligned view p hp hit ok obs
  exact .inr ⟨obs,pa,u,tr,Classical.byContradiction fun diff => excl (changed diff)⟩

end IsaWitness.Chip.GB10
end
