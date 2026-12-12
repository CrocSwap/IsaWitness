/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDirection
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000

theorem gb10_sve_no_read_after_write {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := dataVATraceV3 (eventDelta s final)
    (∀ a ∈ rows, ∀ b ∈ rows, a.2.2 = b.2.2) ∧
    rows.Pairwise (fun a b => a.2.2 = true → b.2.2 ≠ false) := by
  intro rows
  by_cases empty : rows = []
  · simp [empty]
  obtain ⟨wr,_,all,_⟩ := gb10_sve_trace_direction H matched host wb aligned view p hp hit ok empty
  have uniform (a) (ha : a ∈ rows) : a.2.2 = wr := by
    obtain ⟨_,rfl⟩ := all a ha
    rfl
  refine ⟨fun a ha b hb => (uniform a ha).trans (uniform b hb).symm,?_⟩
  suffices every : ∀ xs : List (Option Nat × Nat × Bool), (∀ a ∈ xs, a.2.2 = wr) →
      xs.Pairwise (fun a b => a.2.2 = true → b.2.2 ≠ false) from every rows uniform
  intro xs
  induction xs with
  | nil => exact fun _ => List.Pairwise.nil
  | cons a xs ih =>
    intro same
    refine List.pairwise_cons.mpr ⟨?_,ih fun b hb => same b (List.mem_cons_of_mem _ hb)⟩
    intro b hb write read
    have eq := (same a List.mem_cons_self).trans (same b (List.mem_cons_of_mem _ hb)).symm
    rw [write,read] at eq
    contradiction

theorem gb10_sve_no_read_of_written {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ va, (false,va) ∈ bytes → (true,va) ∉ bytes := by
  intro project accesses bytes va read write
  have uniform := (gb10_sve_no_read_after_write H matched host wb aligned view p hp hit ok).1
  have source (wr : Bool) (mem : (wr,va) ∈ bytes) :
      ∃ row ∈ dataVATraceV3 (eventDelta s final), row.2.2 = wr := by
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,_,eq⟩ := List.mem_map.mp mem
    exact ⟨row,hr,(Prod.mk.inj eq).1⟩
  obtain ⟨a,ha,ra⟩ := source false read
  obtain ⟨b,hb,wb'⟩ := source true write
  have impossible := ra.symm.trans ((uniform a ha b hb).trans wb')
  contradiction

end IsaWitness.Chip.GB10
end
