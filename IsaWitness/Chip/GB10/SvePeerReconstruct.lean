/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveHiddenWrites
public import IsaWitness.Chip.GB10.SveStoreNoRead
public import IsaWitness.Chip.GB10.SveByteCut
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
theorem gb10_sve_peer_reconstruct {real : Type} [SailReal real]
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
      let exclusive := fun va => ((true,va) ∈ xs ∧ (true,va) ∉ ys) ∨
        ((true,va) ∈ ys ∧ (true,va) ∉ xs)
      ∀ (before peerMem newMem : BitVec 64 → BitVec 8)
        (peer : List (Bool × BitVec 64)) (k : Nat),
      let update := fun (mem : BitVec 64 → BitVec 8) va =>
        if (true,va) ∈ peer.take k then peerMem va else mem va
      let ordered := xs = ys ∧ (obs s final).take m = (obs s₂ final₂).take n
      ((∀ va, exclusive va → newMem va ≠ update before va) →
        (copy xs (update before) newMem = copy ys (update before) newMem ↔ ordered)) ∧
      ((∀ va, exclusive va → (true,va) ∉ peer.take k ∧ newMem va ≠ before va) →
        (update (copy xs before newMem) = update (copy ys before newMem) ↔ ordered)) := by
  intro store store₂ project obs flat m n xs ys copy exclusive before peerMem newMem peer k update ordered
  have reconstruct (same : ∀ va, exclusive va → False) : ordered := by
    have sets (va : BitVec 64) : (true,va) ∈ xs ↔ (true,va) ∈ ys := by
      constructor
      · intro l
        exact Classical.byContradiction fun r => same va (.inl ⟨l,r⟩)
      · intro r
        exact Classical.byContradiction fun l => same va (.inr ⟨r,l⟩)
    exact gb10_sve_commit_order H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store store₂ m n sets
  constructor
  · intro distinguish
    constructor
    · intro eq
      apply reconstruct
      intro va h
      have point := congrFun eq va
      apply distinguish va h
      rcases h with ⟨l,r⟩ | ⟨r,l⟩
      · simpa only [copy,ite_eq_left l,ite_eq_right r] using point
      · simpa only [copy,ite_eq_left r,ite_eq_right l] using point.symm
    · intro o
      rw [o.1]
  intro distinguish
  constructor
  · intro eq
    apply reconstruct
    intro va h
    obtain ⟨miss,diff⟩ := distinguish va h
    have point := congrFun eq va
    simp only [update,ite_eq_right miss] at point
    apply diff
    rcases h with ⟨l,r⟩ | ⟨r,l⟩
    · simpa only [copy,ite_eq_left l,ite_eq_right r] using point
    · simpa only [copy,ite_eq_left r,ite_eq_right l] using point.symm
  · intro o
    rw [o.1]

end IsaWitness.Chip.GB10
end
