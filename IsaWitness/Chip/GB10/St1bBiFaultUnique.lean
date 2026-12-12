/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePartialUnique
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.St1bBiErrorPrefix
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.SveGb10Length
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
theorem gb10_st1bBi_fault_unique {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0) :
    let rows := dataVATraceV3 (eventDelta s final)
    rows.Nodup ∧ (rows.map Prod.fst).Nodup ∧
      (∀ va : Nat, (rows.map Prod.fst).count (some va) ≤ 1) ∧
      ∀ row, rows.count row ≤ 1 := by
  dsimp only
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above
  rcases paths with ⟨_,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨_,_,empty⟩ := sve_poll_events H matched taken
    simp [empty]
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨_,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have mt := sve_fetch_match H reach matched
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  obtain ⟨hostX,wbX⟩ := sve_fetch_wb H reach aligned view host wb
  rw [← eq] at dec
  obtain ⟨x,_,_,partialWrites⟩ := gb10_st1bBi_error_prefix q sX sel ready phase
    inv.1.1.2.1.2 mt ram access inv hostX wbX z dec
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  rw [tr]
  rcases partialWrites with empty | ⟨_,done,i,rest,_,_,cut,events,_⟩
  · simp [empty]
  let n := Forms.Sve.St1bBi.lanes x (lengthAt sX.regs).toNat
  have bound : n ≤ 256 := by
    unfold n Forms.Sve.St1bBi.lanes
    rw [gb10_sve_length mt]
    have hw := Forms.Sve.St1bBi.width_valid x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with h | h | h | h <;> rw [h] <;> decide
  obtain ⟨u,v,c,r,_⟩ := sve_fault_prefix_unique (Forms.Sve.Bytes.base x.rn sX.regs)
    (x.imm4.toInt * n) n _ bound cut (wr := true) events
  exact ⟨u,v,c,r⟩

end IsaWitness.Chip.GB10
end
