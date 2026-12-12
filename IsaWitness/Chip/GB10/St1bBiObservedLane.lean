/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiSpEvents
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import IsaWitness.Std.Forms.Sve.St1bBi.Encode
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


open SimdLength IsaWitness.Std.Exception.SvcDecode
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
open Forms.Sve Forms.Sve.St1bBi Forms.Sve.Bytes
theorem gb10_st1bBi_observed_lane {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {row : Option Nat × Nat × Bool} (seen : row ∈ dataVATraceV3 (eventDelta s final)) :
    cycleA64Word s = some w ∧
    ∃ x : Fields, encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
      ∃ j : Nat, j < lanes x vl ∧ Mask.active mask (width x) j = true ∧
        row = (some (addr j).toNat,1,true) := by
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨x,word⟩ := encode_onto w hit
    have events := (gb10_st1bBi_sp_events H matched aligned view hit host wb ok user x word).2
    rw [events] at seen
    obtain ⟨j,mem,eq⟩ := List.mem_map.mp seen
    obtain ⟨idx,active⟩ := List.mem_filter.mp mem
    obtain ⟨k,bound,rfl⟩ := List.mem_range'.mp idx
    exact ⟨(gb10_sve_word_retires H matched aligned view p hp hit ok user).1,x,word,_,by simpa using bound,active,eq.symm⟩
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user
  rcases paths with ⟨_,_,taken⟩ | ⟨obs,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨_,_,empty⟩ := sve_poll_events H matched taken
    simp [empty] at seen
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨_,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have mt := sve_fetch_match H reach matched
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  obtain ⟨hostX,wbX⟩ := sve_fetch_wb H reach aligned view host wb
  rw [← eq] at dec
  obtain ⟨x,word,_,partialWrites⟩ := gb10_st1bBi_error_prefix q sX sel ready phase
    inv.1.1.2.1.2 mt ram access inv hostX wbX z dec
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  rw [tr] at seen
  rcases partialWrites with empty | ⟨_,done,i,rest,_,_,cut,events,_⟩
  · simp [empty] at seen
  rw [events] at seen
  obtain ⟨j,hj,ev⟩ := List.mem_map.mp seen
  obtain ⟨_,g,pr,_⟩ := sve_stage_one_entry H reach aligned view
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  unfold pValue at cut
  unfold Bytes.base at ev
  rw [SveFetchExample.length_frame H reach,pr] at cut
  rw [SveFetchExample.length_frame H reach,sp,g] at ev
  have active := List.mem_filter.mp (cut.symm ▸ List.mem_append_left (i :: rest) hj :
    j ∈ (List.range' 0 (lanes x (lengthAt s.regs).toNat)).filter fun k : Nat =>
      Mask.active (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) s.regs) (width x) k)
  refine ⟨obs,x,word.trans eq,j,?_,active.2,ev.symm⟩
  obtain ⟨k,bound,rfl⟩ := List.mem_range'.mp active.1
  simpa using bound
end IsaWitness.Chip.GB10
end
