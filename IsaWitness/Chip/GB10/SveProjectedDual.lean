/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStorePrefixMem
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
theorem gb10_sve_projected_dual {real : Type} [SailReal real]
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
    ∀ project : Option Nat → BitVec 64,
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
    ∀ m n left right low high,
      let first := ((dataVATraceV3 (eventDelta s final)).take m).map (fun r => project r.1)
      let second := ((dataVATraceV3 (eventDelta s₂ final₂)).take n).map (fun r => project r.1)
      let changed := fun xs mem k va => commit xs mem low k va ≠ commit xs mem high k va
      (∀ va, va ∈ first ∨ va ∈ second → low va ≠ high va) →
      ((∀ va, changed bytes left m va ↔ changed bytes₂ right n va) ↔
        ∀ va, va ∈ first ↔ va ∈ second) := by
  intro store store₂ project accesses accesses₂ flat bytes bytes₂ commit m n left right low high first second changed sep
  have detect (xs : List (Bool × BitVec 64)) mem k (touched : List (BitVec 64)) (va : BitVec 64)
      (eq : (true,va) ∈ xs.take k ↔ va ∈ touched) (diff : va ∈ touched → low va ≠ high va) :
      changed xs mem k va ↔ va ∈ touched := by
    by_cases h : (true,va) ∈ xs.take k
    · simp [changed,commit,h,eq.mp h,diff (eq.mp h)]
    · simp [changed,commit,h,mt eq.mpr h]
  have a (va) : changed bytes left m va ↔ va ∈ first := detect bytes left m first va
    (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok store project low high m va).1
    (fun h => sep va (.inl h))
  have b (va) : changed bytes₂ right n va ↔ va ∈ second := detect bytes₂ right n second va
    (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store₂ project low high n va).1
    (fun h => sep va (.inr h))
  simp only [a,b]

end IsaWitness.Chip.GB10
end
