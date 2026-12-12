/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_probe_support {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let commit := fun (before newMem : BitVec 64 → BitVec 8) (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ bytes.take n then newMem va else before va
    ∀ k before low high,
      let changed := fun va => commit before low k va ≠ commit before high k va
      (∀ va, changed va ↔ (true,va) ∈ bytes.take k ∧ low va ≠ high va) ∧
      ((∀ va, changed va ↔ (true,va) ∈ bytes.take k) ↔
       ∀ va, (true,va) ∈ bytes.take k → low va ≠ high va) ∧
      (∀ va, changed va → (false,va) ∉ bytes) := by
  intro project accesses bytes commit k before low high changed
  have spec (va) : changed va ↔ (true,va) ∈ bytes.take k ∧ low va ≠ high va := by
    by_cases h : (true,va) ∈ bytes.take k <;> simp [changed,commit,h]
  refine ⟨spec,?_,?_⟩
  · constructor
    · intro exactSet va wrote
      exact ((spec va).mp ((exactSet va).mpr wrote)).2
    · intro sep va
      exact ⟨fun diff => ((spec va).mp diff).1,fun wrote => (spec va).mpr ⟨wrote,sep va wrote⟩⟩
  intro va diff read
  exact gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project va read
    (List.take_subset k bytes ((spec va).mp diff).1)

end IsaWitness.Chip.GB10
end
