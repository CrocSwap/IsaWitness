/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLateInner
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_pending_inactive {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →

    ∀ (project : Option Nat → BitVec 64) (n : Nat),
    let rows := dataVATraceV3 (eventDelta s final)
    let xs := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := xs.flatMap fun a => (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    n < bytes.length →
    (∀ x : Ld1bBr.Fields, Ld1bBr.encode x = w → ∃ i : Nat, i < 16 ∧
      Mask.active (Bytes.pValue (Ld1bBr.pg x) 16 s.regs) 8 i = false) →
    (∀ x : Ld1bBi.Fields, Ld1bBi.encode x = w → ∃ i : Nat, i < 16 ∧
      Mask.active (Bytes.pValue (Ld1bBi.pg x) 16 s.regs) 8 i = false) →
    (∀ x : St1bBr.Fields, St1bBr.encode x = w → ∃ i : Nat, i < 16 ∧
      Mask.active (Bytes.pValue (St1bBr.pg x) 16 s.regs) (St1bBr.width x) i = false) →
    (∀ x : St1bBi.Fields, St1bBi.encode x = w → ∃ i : Nat, i < 16 ∧
      Mask.active (Bytes.pValue (St1bBi.pg x) 16 s.regs) (St1bBi.width x) i = false) →
    n ≤ 13 := by
  intro above project n rows xs bytes strict br bi sr si
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨_,_,forms⟩ := gb10_sve_late_inner H matched host wb aligned view p hp hit ok above project n strict high
  rcases forms with ⟨x,word,bits⟩ | ⟨x,word,bits⟩ | ⟨x,word,bits⟩ | ⟨x,word,bits⟩
  · obtain ⟨i,lt,off⟩ := br x word
    rw [bits i lt] at off
    contradiction
  · obtain ⟨i,lt,off⟩ := bi x word
    rw [bits i lt] at off
    contradiction
  · obtain ⟨i,lt,off⟩ := sr x word
    rw [bits i lt] at off
    contradiction
  · obtain ⟨i,lt,off⟩ := si x word
    rw [bits i lt] at off
    contradiction

end IsaWitness.Chip.GB10
end
