/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreReconstruct
public import IsaWitness.Chip.GB10.SveCommitOrder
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
theorem gb10_sve_commit_pending {real : Type} [SailReal real]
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
      let pending := fun zs : List (Bool × BitVec 64 × Nat) =>
        (List.range' 1 (zs.length - 1)).map fun k => zs.take k
      let a := pending ((obs s final).take m)
      let b := pending ((obs s₂ final₂).take n)
      a = b ∧ a.Nodup ∧ b.Nodup ∧ a.length = b.length ∧
        a.length = min m (obs s final).length - 1 ∧
        b.length = min n (obs s₂ final₂).length - 1 := by
  intro store store₂ project obs flat m n xs ys copy same pending a b
  have eq := ((gb10_sve_store_reconstruct H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store store₂ m n).mp same).2
  have both : a = b := congrArg pending eq
  have unique (zs : List (Bool × BitVec 64 × Nat)) : (pending zs).Nodup := by
    have lengths : (pending zs).map List.length = List.range' 1 (zs.length - 1) := by
      unfold pending
      rw [List.map_map]
      conv => rhs; rw [← List.map_id (List.range' 1 (zs.length - 1))]
      apply List.map_congr_left
      intro k hk
      obtain ⟨i,lt,rfl⟩ := List.mem_range'.mp hk
      exact List.length_take.trans (Nat.min_eq_left (by omega))
    have h : ((pending zs).map List.length).Nodup := by rw [lengths]; exact List.nodup_range'
    exact (List.pairwise_map.mp h).imp fun ne e => ne (congrArg List.length e)
  exact ⟨both,unique _,unique _,congrArg List.length both,by simp [a,pending],by simp [b,pending]⟩

end IsaWitness.Chip.GB10
end
