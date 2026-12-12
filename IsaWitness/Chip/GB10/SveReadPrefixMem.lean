/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDirection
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
theorem gb10_sve_read_prefix_mem {real : Type} [SailReal real]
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
    ∀ (n : Nat) (α : Type) (mem new : BitVec 64 → α),
      (fun va => if (true,va) ∈ bytes.take n then new va else mem va) = mem := by
  intro load project accesses bytes n α mem new
  funext va
  apply ite_eq_right
  intro written
  have h : (true,va) ∈ bytes := List.mem_of_mem_take written
  obtain ⟨access,ha,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨i,_,eq⟩ := List.mem_map.mp hm
  have write : row.2.2 = true := (Prod.mk.inj eq).1
  obtain ⟨wr,key,allRows,_⟩ := gb10_sve_trace_direction H matched host wb aligned view p hp hit ok
    (List.ne_nil_of_mem hr)
  obtain ⟨_,rfl⟩ := allRows row hr
  cases wr
  · contradiction
  · rcases load with e | e <;> rw [e] at key <;> revert key <;> decide +kernel

end IsaWitness.Chip.GB10
end
