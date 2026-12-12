/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreReconstruct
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
theorem gb10_sve_prefix_transfer {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {w₂ : BitVec 32} {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (p₂ : Pattern model) (hp₂ : p₂ ∈ patterns)
    (hit₂ : w₂ &&& p₂.descriptor.mask = p₂.descriptor.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂) :
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    (p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) →
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let obs := fun a b : State => (dataVATraceV3 (eventDelta a b)).map fun r =>
      (r.2.2,project r.1,r.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ m n,
      let xs := (flat (obs s final)).take m
      let ys := (flat (obs s₂ final₂)).take n
      let copy := fun (items : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8) va =>
        if (true,va) ∈ items then newMem va else before va
      (∀ before newMem, copy xs before newMem = copy ys before newMem) →
      ∀ k before newMem,
        copy (xs.take k) before newMem = copy (ys.take k) before newMem ∧
        ∀ va, (true,va) ∈ xs.take k →
          copy (ys.take k) before newMem va = newMem va ∧ copy ys before newMem va = newMem va ∧
          copy (flat (obs s₂ final₂)) before newMem va = newMem va := by
  intro store store₂ project obs flat m n xs ys copy same k before newMem
  have order : xs = ys :=
    ((gb10_sve_store_reconstruct H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store store₂ m n).mp same).1
  rw [order]
  refine ⟨rfl,?_⟩
  intro va wrote
  have later := List.take_subset k ys wrote
  exact ⟨ite_eq_left wrote,ite_eq_left later,ite_eq_left (List.take_subset n _ later)⟩

end IsaWitness.Chip.GB10
end
