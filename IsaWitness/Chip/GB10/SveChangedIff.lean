/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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

theorem gb10_sve_changed_iff {α : Type} {real : Type} [SailReal real]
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
    (copy va ≠ old va ↔ va ∈ touched ∧ old va ≠ new va) ∧
    (copy va ≠ old va ↔ (true,va) ∈ bytes.take n ∧ old va ≠ new va) := by
  intro rows accesses bytes copy touched
  obtain ⟨mem,hitValue,missValue⟩ :=
    gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok store project old new n va
  change (true,va) ∈ bytes.take n ↔ va ∈ touched at mem
  rw [mem,and_self]
  by_cases h : va ∈ touched
  · have e : copy va = new va := hitValue h
    rw [e,and_iff_right h]
    exact ne_comm
  · have e : copy va = old va := missValue h
    simp [e,h]

end IsaWitness.Chip.GB10
end
