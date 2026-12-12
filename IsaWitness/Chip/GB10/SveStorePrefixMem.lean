/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveByteCut
public import IsaWitness.Chip.GB10.SveByteEvents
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

theorem gb10_sve_store_prefix_mem {α : Type} {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey)
    (project : Option Nat → BitVec 64) (old new : BitVec 64 → α) (n : Nat) (va : BitVec 64) :
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun x : BitVec 64 => if (true,x) ∈ bytes.take n then new x else old x
    let touched := (rows.take n).map fun row => project row.1
    ((true,va) ∈ bytes.take n ↔ va ∈ touched) ∧
    (va ∈ touched → copy va = new va) ∧ (va ∉ touched → copy va = old va) := by
  intro rows accesses bytes copy touched
  have shape (a) (ha : a ∈ accesses) : a.2.2 = 1 ∧ a.1 = true := by
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,wr,rfl,key⟩ := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 row mem
    cases wr
    · simp only [Bool.false_eq_true,ite_false] at key
      exfalso
      rcases store with h | h <;> rw [h] at key <;> revert key <;> decide +kernel
    · exact ⟨rfl,rfl⟩
  have flat : bytes = rows.map (fun row => (true,project row.1)) := by
    unfold bytes
    rw [unit_flat accesses (fun a ha => (shape a ha).1)]
    unfold accesses
    rw [List.map_map]
    apply List.map_congr_left
    intro row hr
    have bit : row.2.2 = true := (shape _ (List.mem_map_of_mem hr)).2
    simp only [Function.comp_apply,bit]
  have eq : (true,va) ∈ bytes.take n ↔ va ∈ touched := by
    rw [flat,← List.map_take]
    constructor
    · intro h
      obtain ⟨r,hr,e⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨r,hr,(Prod.mk.inj e).2⟩
    · intro h
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨r,hr,rfl⟩
  exact ⟨eq,fun yes => ite_eq_left (eq.mpr yes),fun no => ite_eq_right (fun h => no (eq.mp h))⟩

end IsaWitness.Chip.GB10
end
