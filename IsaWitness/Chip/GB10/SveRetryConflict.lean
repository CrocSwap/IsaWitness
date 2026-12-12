/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePrefixConflict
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
theorem gb10_sve_retry_conflict {real : Type} [SailReal real]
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
    let xs := dataVATraceV3 (eventDelta s final)
    let ys := dataVATraceV3 (eventDelta s₂ final₂)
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
    ∀ (before newMem newMem₂ : BitVec 64 → BitVec 8) (a : Nat),
      some a ∈ xs.map Prod.fst → some a ∈ ys.map Prod.fst →
      let va := project (some a)
      newMem va ≠ newMem₂ va →
      let ab := commit bytes₂ (commit bytes before newMem xs.length) newMem₂ ys.length
      let ba := commit bytes (commit bytes₂ before newMem₂ ys.length) newMem xs.length
      ab va = newMem₂ va ∧ ba va = newMem va ∧ ab va ≠ ba va ∧ ab ≠ ba := by
  intro store store₂ project xs ys accesses accesses₂ flat bytes bytes₂ commit before newMem newMem₂ a
    left right va diff ab ba
  have l : (true,va) ∈ bytes.take xs.length := by
    apply (gb10_sve_store_prefix_mem H matched host wb aligned view p hp hit ok store project
      before newMem xs.length va).1.mpr
    obtain ⟨row,h,e⟩ := List.mem_map.mp left
    exact List.mem_map.mpr ⟨row,by change row ∈ xs.take xs.length; rw [List.take_length]; exact h,
      congrArg project e⟩
  have r : (true,va) ∈ bytes₂.take ys.length := by
    apply (gb10_sve_store_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store₂ project
      before newMem₂ ys.length va).1.mpr
    obtain ⟨row,h,e⟩ := List.mem_map.mp right
    exact List.mem_map.mpr ⟨row,by change row ∈ ys.take ys.length; rw [List.take_length]; exact h,
      congrArg project e⟩
  obtain ⟨lastB,lastA,unequal,conflict,_⟩ := gb10_sve_prefix_conflict H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project before newMem newMem₂
    xs.length ys.length va l r diff
  exact ⟨lastB,lastA,unequal,conflict⟩

end IsaWitness.Chip.GB10
end
