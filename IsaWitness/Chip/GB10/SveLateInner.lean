/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveFaultCount
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
public import IsaWitness.Chip.GB10.SveDataObserved
public import IsaWitness.Chip.GB10.Ld1bBrFifteen
public import IsaWitness.Chip.GB10.Ld1bBiFifteen
public import IsaWitness.Chip.GB10.St1bBrFifteen
public import IsaWitness.Chip.GB10.St1bBiFifteen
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
theorem gb10_sve_late_inner {real : Type} [SailReal real]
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
    n < bytes.length → 14 ≤ n →
      n = 14 ∧ bytes.length = 15 ∧
      ((∃ x : Ld1bBr.Fields, Ld1bBr.encode x = w ∧ ∀ i : Nat, i < 16 → Mask.active (Bytes.pValue (Ld1bBr.pg x) 16 s.regs) 8 i = true) ∨
      (∃ x : Ld1bBi.Fields, Ld1bBi.encode x = w ∧ ∀ i : Nat, i < 16 → Mask.active (Bytes.pValue (Ld1bBi.pg x) 16 s.regs) 8 i = true) ∨
      (∃ x : St1bBr.Fields, St1bBr.encode x = w ∧ ∀ i : Nat, i < 16 → Mask.active (Bytes.pValue (St1bBr.pg x) 16 s.regs) (St1bBr.width x) i = true) ∨
      (∃ x : St1bBi.Fields, St1bBi.encode x = w ∧ ∀ i : Nat, i < 16 → Mask.active (Bytes.pValue (St1bBi.pg x) 16 s.regs) (St1bBi.width x) i = true)) := by
  intro above project n rows xs bytes strict high
  have size : bytes.length = rows.length := by
    have eq := (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun l k => l.take k) (by intro k; simp) (by intros; rfl) (by intros; rfl) n).2.1
    exact (congrArg List.length eq).trans (List.length_map _)
  have empty : rows ≠ [] := by intro e; rw [e,List.length_nil] at size; omega
  obtain ⟨first,rest,eq⟩ := List.exists_cons_of_ne_nil empty
  obtain ⟨_,lower,upper,_⟩ := gb10_sve_fault_count H matched host wb aligned view p hp hit ok above first rest eq
  rw [← eq] at lower
  have full : rows.length = 15 := by omega
  refine ⟨by omega,by omega,?_⟩
  unfold rows at empty full
  have key := (gb10_sve_data_observed H matched host aligned view p hp hit ok empty).2.2.1
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · exfalso; revert key; decide +kernel
  · obtain ⟨x,word⟩ := Ld1bBr.encode_onto w hit
    exact .inl ⟨x,word,(gb10_ld1bBr_fifteen H matched aligned view host wb hit ok above x word full).1⟩
  · obtain ⟨x,rfl⟩ := Ld1bBi.encode_onto w hit
    exact .inr (.inl ⟨x,rfl,(gb10_ld1bBi_fifteen H matched host wb aligned view hit ok above full).1⟩)
  · obtain ⟨x,word,_,bits,_⟩ := gb10_st1bBr_fifteen H matched host wb aligned view hit ok above full
    exact .inr (.inr (.inl ⟨x,word,bits⟩))
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w hit
    have bits := (gb10_st1bBi_fifteen H matched host wb aligned view hit ok above full).2.1
    exact .inr (.inr (.inr ⟨x,rfl,bits⟩))

end IsaWitness.Chip.GB10
end
