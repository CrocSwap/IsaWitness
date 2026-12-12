/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bBiErrorPrefix
public import IsaWitness.Chip.GB10.SveStrictPrefix
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_st1bBi_fault_events {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0) :
    EventsPrefix s final ∧ (dataVATraceV3 (eventDelta s final)).length < 16 ∧
      ∀ row ∈ dataVATraceV3 (eventDelta s final), ∃ va, row = (some va,1,true) := by
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above
  rcases paths with ⟨_,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    exact ⟨pre,by rw [empty]; decide,by rw [empty]; simp⟩
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨pre,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have mt := sve_fetch_match H reach matched
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  obtain ⟨hostX,wbX⟩ := sve_fetch_wb H reach aligned view host wb
  rw [← eq] at dec
  obtain ⟨x,_,_,casesOut⟩ := gb10_st1bBi_error_prefix q sX sel ready phase
    inv.1.1.2.1.2 mt ram access inv hostX wbX z dec
  refine ⟨pre,?_⟩
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  rw [tr]
  rcases casesOut with empty | ⟨_,done,j,rest,cut,d,splitAt,trace,_⟩
  · rw [empty]
    exact ⟨by decide,by simp⟩
  rw [trace]
  constructor
  · rw [List.length_map]
    have lt := sve_strict_prefix splitAt
    exact Nat.lt_of_lt_of_le lt (sve_gb10_lanes mt (Forms.Sve.St1bBi.width_valid x))
  · intro row h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact ⟨_,rfl⟩

end IsaWitness.Chip.GB10
end
