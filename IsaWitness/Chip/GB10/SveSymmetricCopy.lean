/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveCommitSetIff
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
theorem gb10_sve_symmetric_copy {real : Type} [SailReal real]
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
    ∀ m n before newMem,
      let exclusive := fun va =>
        ((true,va) ∈ bytes.take m ∧ (true,va) ∉ bytes₂.take n) ∨
        ((true,va) ∉ bytes.take m ∧ (true,va) ∈ bytes₂.take n)
      let left := commit bytes before newMem m
      let right := commit bytes₂ before newMem n
      (left = right ↔ ∀ va, exclusive va → newMem va = before va) ∧
      (∀ va, left va ≠ right va ↔ exclusive va ∧ newMem va ≠ before va) ∧
      ((∀ va, ¬exclusive va) ↔ ∀ old payload, commit bytes old payload m = commit bytes₂ old payload n) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before newMem exclusive left right
  have point (va) : left va ≠ right va ↔ exclusive va ∧ newMem va ≠ before va := by
    by_cases a : (true,va) ∈ bytes.take m <;> by_cases b : (true,va) ∈ bytes₂.take n <;>
      simp [left,right,commit,exclusive,a,b,ne_comm]
  refine ⟨?_,point,?_⟩
  · constructor
    · intro eq va h
      exact Classical.byContradiction fun ne => (point va).mpr ⟨h,ne⟩ (congrFun eq va)
    · intro agree
      funext va
      apply Classical.byContradiction
      intro ne
      obtain ⟨excl,changed⟩ := (point va).mp ne
      exact changed (agree va excl)
  have spec := (gb10_sve_commit_set_iff H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n).1
  refine Iff.trans ?_ spec.symm
  constructor
  · intro none va
    exact ⟨fun a => Classical.byContradiction fun b => none va (.inl ⟨a,b⟩),
      fun b => Classical.byContradiction fun a => none va (.inr ⟨a,b⟩)⟩
  · intro same va h
    exact h.elim (fun a => a.2 ((same va).mp a.1)) (fun b => b.1 ((same va).mpr b.2))

end IsaWitness.Chip.GB10
end
