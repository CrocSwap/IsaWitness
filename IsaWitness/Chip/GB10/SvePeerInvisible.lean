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
theorem gb10_sve_peer_invisible {real : Type} [SailReal real]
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
    ∀ project project₂ : Option Nat → BitVec 64,
    let accesses := (dataVATraceV3 (eventDelta s final)).map fun row =>
      (row.2.2,project row.1,row.2.1)
    let accesses₂ := (dataVATraceV3 (eventDelta s₂ final₂)).map fun row =>
      (row.2.2,project₂ row.1,row.2.1)
    let flat := fun xs : List (Bool × BitVec 64 × Nat) => xs.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let bytes := flat accesses
    let bytes₂ := flat accesses₂
    let commit := fun (xs : List (Bool × BitVec 64)) (before newMem : BitVec 64 → BitVec 8)
        (n : Nat) (va : BitVec 64) =>
      if (true,va) ∈ xs.take n then newMem va else before va
    ∀ (before payload peer : BitVec 64 → BitVec 8) (m n r : Nat),
      let original := commit bytes before payload m
      let between := commit bytes₂ original peer n
      let retried := commit bytes between payload r
      let alone := commit bytes original payload r
      (retried = alone ↔
        ∀ va, (true,va) ∈ bytes₂.take n → peer va ≠ original va → (true,va) ∈ bytes.take r) ∧
      (retried = alone → ∀ va, (false,va) ∈ bytes → between va = before va) ∧
      (∀ va, (false,va) ∈ bytes₂ → between va = original va) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit before payload peer m n r
    original between retried alone
  have covered : retried = alone ↔
      ∀ va, (true,va) ∈ bytes₂.take n → peer va ≠ original va → (true,va) ∈ bytes.take r := by
    constructor
    · intro same va touched diff
      apply Classical.byContradiction
      intro miss
      have point := congrFun same va
      simp only [retried,alone,between,commit,ite_eq_right miss,ite_eq_left touched] at point
      exact diff point
    · intro covers
      funext va
      by_cases h : (true,va) ∈ bytes.take r
      · simp only [retried,alone,commit,ite_eq_left h]
      simp only [retried,alone,commit,ite_eq_right h]
      by_cases touched : (true,va) ∈ bytes₂.take n
      · have same : peer va = original va := Classical.byContradiction fun diff => h (covers va touched diff)
        exact (ite_eq_left touched).trans same
      · exact ite_eq_right touched
  refine ⟨covered,?_,?_⟩
  rotate_left
  ·
    intro va read
    have safe := gb10_sve_no_read_of_written H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project₂ va read
    exact ite_eq_right (fun h => safe (List.mem_of_mem_take h))
  intro same va read
  have safe : (true,va) ∉ bytes :=
    gb10_sve_no_read_of_written H matched host wb aligned view p hp hit ok project va read
  have point := congrFun same va
  have absent (i : Nat) : (true,va) ∉ bytes.take i := fun mem => safe (List.mem_of_mem_take mem)
  simpa only [retried,alone,original,commit,ite_eq_right (absent r),ite_eq_right (absent m)] using point

end IsaWitness.Chip.GB10
end
