/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDualFootprint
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
theorem gb10_sve_peer_selection {real : Type} [SailReal real]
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
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let accesses₂ := (dataVATraceV3 (eventDelta s₂ final₂)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let bytes := flat accesses
    let bytes₂ := flat accesses₂
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (m n : Nat) (before peer low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      ∀ (later : List (Bool × BitVec 64)) (k : Nat),
      (∀ va, (true,va) ∈ bytes.take m → (true,va) ∉ later.take k) →
      (∀ va, (true,va) ∈ bytes₂.take n → (true,va) ∈ later.take k) →
      let finish := fun mem => commit later mem peer k
      let first := fun x => finish (commit bytes before x m)
      let second := fun y => finish (commit bytes₂ before y n)
      let both := fun x y => finish (commit bytes₂ (commit bytes before x m) y n)
      (∀ x y, both x y = first x) ∧
      (∀ y, second y = finish before) ∧
      (∀ va, first low va ≠ first high va ↔ (true,va) ∈ bytes.take m) ∧
      second low = second high ∧
      (∀ va, both low low va ≠ both high high va ↔ (true,va) ∈ bytes.take m) := by
  intro project accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep later k
    apart cover finish first second both
  have erase (base y) : finish (commit bytes₂ base y n) = finish base := by
    funext va
    by_cases mem : (true,va) ∈ bytes₂.take n
    · simp [finish,commit,cover va mem]
    · simp [finish,commit,mem]
  have visible (va) : first low va ≠ first high va ↔ (true,va) ∈ bytes.take m := by
    by_cases hitPeer : (true,va) ∈ later.take k
    · have miss : (true,va) ∉ bytes.take m := fun h => apart va h hitPeer
      simp [first,finish,commit,hitPeer,miss]
    · have eq := ((gb10_sve_dual_footprint H matched host wb aligned view p hp hit ok
        H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project m n
        before before low high sep).1 va).1
      simpa only [first,finish,commit,ite_eq_right hitPeer] using eq
  have twice (x y) : both x y = first x := erase _ _
  refine ⟨twice,erase before,visible,(erase before low).trans (erase before high).symm,?_⟩
  intro va
  rw [twice,twice]
  exact visible va

end IsaWitness.Chip.GB10
end
