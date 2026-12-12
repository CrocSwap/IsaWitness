/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProbeVisible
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
theorem gb10_sve_peer_hidden {real : Type} [SailReal real]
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
      let after := fun j payload => commit bytes₂ (commit bytes before payload m) peer j
      ∀ j, n ≤ j →
        (∀ va, after n low va = after n high va → after j low va = after j high va) ∧
        (∀ va, (true,va) ∈ bytes₂.take n →
          after j low va = peer va ∧ after j high va = peer va) ∧
        (after n low = after n high → after j low = after j high) ∧
        ∀ va, after j low va ≠ after j high va →
          after n low va ≠ after n high va ∧ (true,va) ∉ bytes₂.take j := by
  intro project project₂ accesses accesses₂ flat bytes bytes₂ commit m n before peer low high sep after j le
  have visible := gb10_sve_probe_visible H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ project project₂ m
  have extend (va) (h : (true,va) ∈ bytes₂.take n) : (true,va) ∈ bytes₂.take j := by
    have sub : (true,va) ∈ (bytes₂.take j).take n := by
      rwa [List.take_take,Nat.min_eq_left le]
    exact List.mem_of_mem_take sub
  have prior (va) (h : after j low va ≠ after j high va) :
      after n low va ≠ after n high va ∧ (true,va) ∉ bytes₂.take j := by
    obtain ⟨w,miss⟩ := (visible j before peer low high sep).1 va |>.mp h
    exact ⟨((visible n before peer low high sep).1 va).mpr ⟨w,fun mem => miss (extend va mem)⟩,miss⟩
  have hidden (va) (h : after n low va = after n high va) : after j low va = after j high va :=
    Classical.byContradiction fun ne => (prior va ne).1 h
  refine ⟨hidden,?_,fun eq => funext fun va => hidden va (congrFun eq va),prior⟩
  intro va h
  simp [after,commit,extend va h]

end IsaWitness.Chip.GB10
end
