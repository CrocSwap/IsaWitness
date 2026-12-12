/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStrictPeerLoss
public import IsaWitness.Chip.GB10.SveLossStores
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.St1bBiLastCall
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBrLastCall
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public import IsaWitness.Chip.GB10.St1bBrFifteen
public import IsaWitness.Chip.GB10.St1bBiFifteen
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve Forms.Sve.Bytes
theorem gb10_sve_strict_loss_mask {real : Type} [SailReal real]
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
    ∀ (m n : Nat) (before peer low high : BitVec 64 → BitVec 8),
      (∀ va, low va ≠ high va) →
      let prior := fun payload => commit bytes before payload m
      let after := fun payload => commit bytes₂ (prior payload) peer n
      ∀ lost : List (BitVec 64), lost.Nodup →
      (∀ va ∈ lost, prior low va ≠ prior high va ∧ after low va = after high va) →
      final₂.regs.PSTATE.EL ≠ EL0 → n < (dataVATraceV3 (eventDelta s₂ final₂)).length →
      lost.length = 14 → n = 14 ∧
      (p.key = st1bBrKey ∨ p.key = st1bBiKey) ∧
      ((p₂.key = st1bBrKey ∧ ∃ x : St1bBr.Fields, St1bBr.encode x = w₂ ∧
        St1bBr.lanes x 128 = 16 ∧ ∀ i : Nat, i < 16 →
          Mask.active (pValue (St1bBr.pg x) 16 s₂.regs) (St1bBr.width x) i = true) ∨
       (p₂.key = st1bBiKey ∧ ∃ x : St1bBi.Fields, St1bBi.encode x = w₂ ∧
        St1bBi.lanes x 128 = 16 ∧ ∀ i : Nat, i < 16 →
          Mask.active (pValue (St1bBi.pg x) 16 s₂.regs) (St1bBi.width x) i = true)) := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep
    prior after lost unique hidden above strict full
  obtain ⟨cut,count⟩ := (gb10_sve_strict_peer_loss H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high
    sep lost unique hidden above strict).2 full
  obtain ⟨store,key⟩ := gb10_sve_loss_stores H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m n before peer low high
    sep lost unique hidden (List.ne_nil_of_length_pos (by omega))
  refine ⟨cut,store,?_⟩
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp₂
  rcases hp₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (exfalso; revert key; decide +kernel)
  · obtain ⟨x,e,l,all,_⟩ := gb10_st1bBr_fifteen H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ above count
    exact .inl ⟨rfl,x,e,l,all⟩
  · obtain ⟨x,rfl⟩ := St1bBi.encode_onto w₂ hit₂
    obtain ⟨l,all,_⟩ := gb10_st1bBi_fifteen H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ above count
    exact .inr ⟨rfl,x,rfl,l,all⟩

end IsaWitness.Chip.GB10
end
