/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSymmetricCopy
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
theorem gb10_sve_peer_mask_iff {real : Type} [SailReal real]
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
    ∀ (m n : Nat) (before newMem payload : BitVec 64 → BitVec 8)
        (peer : List (Bool × BitVec 64)) (k : Nat),
      let exclusive := fun va => ((true,va) ∈ bytes.take m ∧ (true,va) ∉ bytes₂.take n) ∨
        ((true,va) ∉ bytes.take m ∧ (true,va) ∈ bytes₂.take n)
      let left := commit peer (commit bytes before newMem m) payload k
      let right := commit peer (commit bytes₂ before newMem n) payload k
      (left = right ↔ ∀ va, exclusive va → before va ≠ newMem va → (true,va) ∈ peer.take k) ∧
      ((∀ base data, commit peer (commit bytes base data m) payload k =
        commit peer (commit bytes₂ base data n) payload k) ↔
        ∀ va, exclusive va → (true,va) ∈ peer.take k) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before newMem payload peer k
    exclusive left right
  have fixed (base data : BitVec 64 → BitVec 8) :
      commit peer (commit bytes base data m) payload k =
        commit peer (commit bytes₂ base data n) payload k ↔
        ∀ va, exclusive va → base va ≠ data va → (true,va) ∈ peer.take k := by
    have point := (gb10_sve_symmetric_copy H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n base data).2.1
    constructor
    · intro eq va ex diff
      apply Classical.byContradiction
      intro miss
      apply (point va).mpr ⟨ex,Ne.symm diff⟩
      simpa only [commit,ite_eq_right miss] using congrFun eq va
    · intro covered
      funext va
      by_cases h : (true,va) ∈ peer.take k
      · simp [commit,h]
      simp only [commit,ite_eq_right h]
      apply Classical.byContradiction
      intro ne
      obtain ⟨ex,diff⟩ := (point va).mp ne
      exact h (covered va ex (Ne.symm diff))
  refine ⟨fixed before newMem,?_,?_⟩
  · intro all va ex
    exact (fixed (fun _ => 0) (fun _ => 1)).mp (all _ _) va ex (by decide)
  · intro cover base data
    exact (fixed base data).mpr fun va ex _ => cover va ex

end IsaWitness.Chip.GB10
end
