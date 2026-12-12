/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveStoreNoRead
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_covered_history {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (write : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    ∀ (project : Option Nat → BitVec 64) (k : Nat),
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (mem : BitVec 64 → BitVec 8)
        (entry : List (Bool × BitVec 64) × (BitVec 64 → BitVec 8)) (va : BitVec 64) =>
      if (true,va) ∈ entry.1 then entry.2 va else mem va
    ∀ (history : List (List (Bool × BitVec 64) × (BitVec 64 → BitVec 8))) before payload,
      (∀ e ∈ history, ∀ va, (true,va) ∈ e.1 → va ∈ (rows.take k).map (fun r => project r.1)) →
      commit (history.foldl commit before) (bytes.take k,payload) =
        commit before (bytes.take k,payload) := by
  intro project k rows accesses bytes commit history before payload cover
  have flat : bytes = rows.map (fun r => (r.2.2,project r.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  funext va
  by_cases h : (true,va) ∈ bytes.take k
  · simp [commit,h]
  have miss : ∀ e ∈ history, (true,va) ∉ e.1 := by
    intro e he mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (cover e he va mem)
    obtain ⟨addr,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok write r
      (List.mem_of_mem_take hr)
    apply h
    rw [flat,← List.map_take]
    exact List.mem_map.mpr ⟨_,hr,rfl⟩
  clear cover
  simp only [commit,ite_eq_right h]
  change history.foldl commit before va = before va
  induction history generalizing before with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons,ih _ (fun a ha => miss a (List.mem_cons_of_mem _ ha))]
    exact ite_eq_right (miss e List.mem_cons_self)
end IsaWitness.Chip.GB10
end
