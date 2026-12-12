/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTwoProbes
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
theorem gb10_sve_disjoint_probe {real : Type} [SailReal real]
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
      ∀ (before peer : BitVec 64 → BitVec 8) (locations : List (BitVec 64)),
      let update := fun (mem : BitVec 64 → BitVec 8) a => if a ∈ locations then peer a else mem a
      let low := fun _ : BitVec 64 => (0 : BitVec 8)
      let high := fun _ : BitVec 64 => (255 : BitVec 8)
      (∀ va ∈ locations, (true,va) ∉ xs ∧ (true,va) ∉ ys) →
      (∀ payload, update (copy xs before payload) = copy xs (update before) payload ∧
        update (copy ys before payload) = copy ys (update before) payload) ∧
      (update (copy xs before low) = update (copy ys before low) ∧
       update (copy xs before high) = update (copy ys before high) ↔
       xs = ys ∧ (obs s final).take m = (obs s₂ final₂).take n) ∧
      ∀ payload va, (true,va) ∈ xs ∨ (true,va) ∈ ys →
        update (copy xs before payload) va = copy xs before payload va ∧
        update (copy ys before payload) va = copy ys before payload va := by
  intro store store₂ project obs flat m n xs ys copy before peer locations update low high apart
  have commute (items : List (Bool × BitVec 64)) (disjoint : ∀ va ∈ locations, (true,va) ∉ items)
      (payload : BitVec 64 → BitVec 8) :
      update (copy items before payload) = copy items (update before) payload := by
    funext va
    by_cases h : va ∈ locations
    · simp [update,copy,h,disjoint va h]
    · simp [update,copy,h]
  have left := commute xs (fun a h => (apart a h).1)
  have right := commute ys (fun a h => (apart a h).2)
  refine ⟨fun v => ⟨left v,right v⟩,?_,?_⟩
  · rw [left low,right low,left high,right high]
    exact (gb10_sve_two_probes H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store store₂ m n (update before)).1
  · intro payload va seen
    have absent : va ∉ locations :=
      fun h => seen.elim (apart va h).1 (apart va h).2
    simp [update,absent]

end IsaWitness.Chip.GB10
end
