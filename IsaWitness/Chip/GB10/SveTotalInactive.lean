/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.Ld1bBrFullTrace
public import IsaWitness.Chip.GB10.Ld1bBiFullTrace
public import IsaWitness.Chip.GB10.St1bBrFullTrace
public import IsaWitness.Chip.GB10.St1bBiFullTrace
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Chip.GB10.SveTotalTraffic
public import IsaWitness.Chip.GB10.SveFullTraceRetires
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve Forms.Sve.Bytes
theorem gb10_sve_total_inactive {real : Type} [SailReal real]
    (attempts : List (State × State))
    (selected : ∀ pair ∈ attempts,
      let s := pair.1
      let final := pair.2
      ∃ (w : BitVec 32) (c : Translate.Cfg) (acc : AccessDescriptor) (p : Pattern model),
        SveFetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
        Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧ WBMap s ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some w ∧ p ∈ patterns ∧
        w &&& p.descriptor.mask = p.descriptor.value ∧
        (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
        final.regs.PSTATE.EL ≠ EL0)
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := fun pair : State × State => dataVATraceV3 (eventDelta pair.1 pair.2)
    let counts := attempts.map fun pair => (rows pair).length
    (∀ n ∈ counts, 0 < n) → counts.Pairwise (· < ·) →
      let total := counts.sum + (dataVATraceV3 (eventDelta s final)).length
      ((∃ x : Ld1bBr.Fields, Ld1bBr.encode x = w ∧
        ∃ i : Nat, i < 16 ∧ Mask.active (pValue (Ld1bBr.pg x) 16 s.regs) 8 i = false) ∨
      (∃ x : Ld1bBi.Fields, Ld1bBi.encode x = w ∧
        ∃ i : Nat, i < 16 ∧ Mask.active (pValue (Ld1bBi.pg x) 16 s.regs) 8 i = false) ∨
      (∃ x : St1bBr.Fields, St1bBr.encode x = w ∧
        ∃ i : Nat, i < 16 ∧ Mask.active (pValue (St1bBr.pg x) 16 s.regs) (St1bBr.width x) i = false) ∨
      (∃ x : St1bBi.Fields, St1bBi.encode x = w ∧
        ∃ i : Nat, i < 16 ∧ Mask.active (pValue (St1bBi.pg x) 16 s.regs) (St1bBi.width x) i = false)) →
      total < 136 := by
  intro rows counts positive increasing total inactive
  obtain ⟨cap,eq⟩ := gb10_sve_total_traffic attempts selected H matched host wb aligned view p hp hit ok
    positive increasing
  apply Nat.lt_of_le_of_ne cap
  intro full
  have last := (eq full).2.1
  rcases inactive with ⟨x,rfl,i,lt,off⟩ | ⟨x,rfl,i,lt,off⟩ | ⟨x,rfl,i,lt,off⟩ | ⟨x,rfl,i,lt,off⟩
  · obtain ⟨_,_,y,word,_,on,_⟩ := gb10_ld1bBr_full_trace H matched aligned view host wb (Ld1bBr.encode_mask x) ok last
    have same := Ld1bBr.encode_inj word
    subst y
    exact Bool.noConfusion (off.symm.trans (on i lt))
  · obtain ⟨_,_,y,word,on,_⟩ := gb10_ld1bBi_full_trace H matched aligned view host wb (Ld1bBi.encode_mask x) ok last
    have same := Ld1bBi.encode_inj word
    subst y
    exact Bool.noConfusion (off.symm.trans (on i lt))
  · obtain ⟨_,y,word,_,_,on,_⟩ := gb10_st1bBr_full_trace H matched host wb aligned view (St1bBr.encode_mask x) ok last
    have same := St1bBr.encode_inj word
    subst y
    exact Bool.noConfusion (off.symm.trans (on i lt))
  · obtain ⟨_,_,y,word,_,on,_⟩ := gb10_st1bBi_full_trace H matched aligned view host wb (St1bBi.encode_mask x) ok last
    have same := St1bBi.encode_inj word
    subst y
    exact Bool.noConfusion (off.symm.trans (on i lt))

end IsaWitness.Chip.GB10
end
