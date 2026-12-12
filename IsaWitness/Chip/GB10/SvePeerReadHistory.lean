/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePeerReads
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
open scoped List
theorem gb10_sve_peer_read_history {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    ∀ project : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (α : Type) (before : BitVec 64 → α)
      (history : List (List (Bool × BitVec 64) × (BitVec 64 → α))),
    let commit := fun (mem : BitVec 64 → α) (entry : List (Bool × BitVec 64) × (BitVec 64 → α))
        (va : BitVec 64) => if (true,va) ∈ entry.1 then entry.2 va else mem va
    (∀ e ∈ history, ∀ va, (false,va) ∈ bytes → (true,va) ∉ e.1) →
    ∀ n k : Nat,
      let after := (history.take n).foldl commit before
      (∀ a ∈ bytes.take k, a.1 = false ∧ after a.2 = before a.2) ∧
      (bytes.take k).map (fun a => after a.2) = (bytes.take k).map (fun a => before a.2) := by
  intro load project accesses bytes α before history commit apart n k after
  have stable (a : Bool × BitVec 64) (ha : a ∈ bytes.take k) :
      a.1 = false ∧ after a.2 = before a.2 := by
    have read := ((gb10_sve_peer_reads H matched host wb aligned view p hp hit ok
      H matched host wb aligned view p hp hit ok load project project α before before 0
      (by simp) k).1 a ha).1
    have mem : (false,a.2) ∈ bytes := by
      rw [← read]
      exact List.mem_of_mem_take ha
    refine ⟨read,?_⟩
    have same (xs : List (List (Bool × BitVec 64) × (BitVec 64 → α))) (sub : xs ⊆ history)
        (initial : BitVec 64 → α) : xs.foldl commit initial a.2 = initial a.2 := by
      induction xs generalizing initial with
      | nil => rfl
      | cons e es ih =>
        rw [List.foldl_cons,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
        exact ite_eq_right (apart e (sub List.mem_cons_self) _ mem)
    exact same _ (fun _ h => List.mem_of_mem_take h) before
  exact ⟨stable,List.map_congr_left (fun a ha => (stable a ha).2)⟩
end IsaWitness.Chip.GB10
end
