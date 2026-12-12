/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveFlatUnique
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_probe_cardinality {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,BitVec.ofNat 64 (row.1.getD 0),row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (before : BitVec 64 → BitVec 8) (k : Nat),
    let probe := fun (value : BitVec 8) va =>
      if (true,va) ∈ bytes.take k then value else before va
    let written := (bytes.take k).map Prod.snd
    written.Nodup ∧ written.length = min k rows.length ∧
      (∀ va, va ∈ written ↔ probe 0 va ≠ probe 1 va) ∧
      ∀ changed : List (BitVec 64), changed.Nodup →
        (∀ va, va ∈ changed ↔ probe 0 va ≠ probe 1 va) →
        changed.length = min k rows.length := by
  intro rows accesses bytes before k probe written
  have unique : written.Nodup :=
    ((gb10_sve_flat_unique H matched host wb aligned view p hp hit ok).2 _ (List.take_prefix k bytes)).1
  have flat : bytes = rows.map (fun r => (r.2.2,BitVec.ofNat 64 (r.1.getD 0))) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok
      (fun a => BitVec.ofNat 64 (a.getD 0)) (fun xs n => xs.take n)
      (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) k).2.1
  have size : written.length = min k rows.length := by
    unfold written
    rw [List.length_map,List.length_take,flat,List.length_map]
  have seen (va) : va ∈ written ↔ probe 0 va ≠ probe 1 va := by
    constructor
    · intro mem
      obtain ⟨item,h,rfl⟩ := List.mem_map.mp mem
      have all := List.mem_of_mem_take h
      rw [flat] at all
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp all
      obtain ⟨a,rfl⟩ := gb10_sve_store_only H matched host wb aligned view p hp hit ok store row hr
      unfold probe
      rw [ite_eq_left h,ite_eq_left h]
      decide
    · intro diff
      by_cases h : (true,va) ∈ bytes.take k
      · exact List.mem_map.mpr ⟨_,h,rfl⟩
      exact (diff (by simp [probe,h])).elim
  refine ⟨unique,size,seen,?_⟩
  intro changed nodup spec
  rw [← size]
  exact Nat.le_antisymm
    (nodup.length_le_of_subset (fun {va} h => (seen va).mpr ((spec va).mp h)))
    (unique.length_le_of_subset (fun {va} h => (spec va).mpr ((seen va).mp h)))

end IsaWitness.Chip.GB10
end
