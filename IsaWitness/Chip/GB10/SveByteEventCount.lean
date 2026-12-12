/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.Ld1bBrEvents
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
import IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Read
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
open Forms.Sve Forms.Sve.Bytes

theorem gb10_ld1bBi_event_count {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ x : Ld1bBi.Fields, Ld1bBi.encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let mask := pValue (Ld1bBi.pg x) n s.regs
      (dataVATraceV3 (eventDelta s final)).length =
        ((List.range' 0 n).filter fun j : Nat => Mask.active mask 8 j).length := by
  obtain ⟨_,_,x,word,_,_,trace⟩ := gb10_ld1bBi_events H matched aligned view host wb hit ok user
  refine ⟨x,word,?_⟩
  rw [trace,List.length_map] <;> rfl

theorem gb10_ld1bBr_event_count {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ x : Ld1bBr.Fields, Ld1bBr.encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let mask := pValue (Ld1bBr.pg x) n s.regs
      (dataVATraceV3 (eventDelta s final)).length =
        ((List.range' 0 n).filter fun j : Nat => Mask.active mask 8 j).length := by
  obtain ⟨_,_,x,word,_,trace⟩ := gb10_ld1bBr_events H matched aligned view host wb hit ok user
  refine ⟨x,word,?_⟩
  rw [trace,List.length_map] <;> rfl

theorem gb10_st1bBi_event_count {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ x : St1bBi.Fields, St1bBi.encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let mask := pValue (St1bBi.pg x) n s.regs
      (dataVATraceV3 (eventDelta s final)).length =
        ((List.range' 0 (St1bBi.lanes x vl)).filter fun j : Nat => Mask.active mask (St1bBi.width x) j).length := by
  obtain ⟨x,word⟩ := St1bBi.encode_onto w hit
  have trace := (gb10_st1bBi_sp_events H matched aligned view hit host wb ok user x word).2
  refine ⟨x,word,?_⟩
  rw [trace,List.length_map] <;> rfl

theorem gb10_st1bBr_event_count {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0) :
    ∃ x : St1bBr.Fields, St1bBr.encode x = w ∧
      let vl := (lengthAt s.regs).toNat
      let n := Sail.Int.toNatChecked (Int.ediv vl 8)
      let mask := pValue (St1bBr.pg x) n s.regs
      (dataVATraceV3 (eventDelta s final)).length =
        ((List.range' 0 (St1bBr.lanes x vl)).filter fun j : Nat => Mask.active mask (St1bBr.width x) j).length := by
  obtain ⟨_,_,_,x,word,_,trace⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
  refine ⟨x,word,?_⟩
  rw [trace,List.length_map] <;> rfl

end IsaWitness.Chip.GB10
end
