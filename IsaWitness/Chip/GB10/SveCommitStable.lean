/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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

theorem gb10_sve_commit_stable {α : Type} {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey)
    (project : Option Nat → BitVec 64) (old old₂ new new₂ : BitVec 64 → α) (m n : Nat) (le : m ≤ n) (va : BitVec 64) :
    let rows := dataVATraceV3 (eventDelta s final)
    let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun (before after : BitVec 64 → α) (k : Nat) =>
      if (true,va) ∈ bytes.take k then after va else before va
    va ∈ ((rows.take m).map fun row => project row.1) →
      copy old new m = new va ∧ copy old₂ new₂ n = new₂ va ∧
      (copy old new m = copy old₂ new₂ n ↔ new va = new₂ va) := by
  intro rows accesses bytes copy mem
  have incl : rows.take m <+: rows.take n := by
    have sub := List.take_prefix m (rows.take n)
    rw [List.take_take,Nat.min_eq_left le] at sub
    exact sub
  have left : copy old new m = new va :=
    (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok store project old new m va).2.1 mem
  have right : copy old₂ new₂ n = new₂ va :=
    (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok store project old₂ new₂ n va).2.1
      ((incl.map (fun row => project row.1)).subset mem)
  exact ⟨left,right,by rw [left,right]⟩

end IsaWitness.Chip.GB10
end
