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
theorem gb10_sve_suffix_count {real : Type} [SailReal real]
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
    ∀ (boundary : BitVec 64) (len cut : Nat), boundary.toNat % 4096 = 0 → len ≤ 4096 →
      (∀ i : Nat, 1 ≤ i → i ≤ len → (true,boundary - BitVec.ofNat 64 i) ∈ bytes.take cut) →
      len ≤ (bytes.take cut).length ∧ len ≤ min cut rows.length ∧ len ≤ 16 := by
  intro rows accesses bytes boundary len cut alignedPage small covered
  let dist := fun r : Bool × BitVec 64 => (boundary - r.2).toNat
  have incl : List.range' 1 len ⊆ (bytes.take cut).map dist := by
    intro i hi
    rw [List.mem_range'_1] at hi
    have bound : i ≤ len := by omega
    refine List.mem_map.mpr ⟨_,covered i hi.1 bound,?_⟩
    change (boundary - (boundary - BitVec.ofNat 64 i)).toNat = i
    have lt := boundary.isLt
    rw [BitVec.toNat_sub,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega)]
    omega
  have unique : (List.range' 1 len).Nodup := List.nodup_range'
  have count := unique.length_le_of_subset incl
  rw [List.length_range',List.length_map] at count
  have flat : bytes = rows.map (fun r => (r.2.2,BitVec.ofNat 64 (r.1.getD 0))) :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok
      (fun a => BitVec.ofNat 64 (a.getD 0)) (fun xs n => xs.take n)
      (fun n => by simp) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) cut).2.1
  refine ⟨count,?_⟩
  rw [List.length_take,flat,List.length_map] at count
  have cap : rows.length ≤ 16 := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).1
  exact ⟨count,by omega⟩

end IsaWitness.Chip.GB10
end
