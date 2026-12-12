/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceDirection
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000

open scoped List
theorem gb10_sve_store_only {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey) :
    ∀ row ∈ dataVATraceV3 (eventDelta s final), ∃ va, row = (some va,1,true) := by
  intro row h
  obtain ⟨wr,key,allRows,_⟩ := gb10_sve_trace_direction H matched host wb aligned view p hp hit ok
    (List.ne_nil_of_mem h)
  cases wr
  · exfalso
    rcases store with e | e <;> rw [e] at key <;> revert key <;> decide +kernel
  · exact allRows row h

/-- Every subsequence of two store attempts contains only byte writes.
The attempts may share any prefix, including an empty or complete one. -/
theorem gb10_sve_store_no_read {real : Type} [SailReal real]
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
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (store : p.key = st1bBrKey ∨ p.key = st1bBiKey)
    (store₂ : p₂.key = st1bBrKey ∨ p₂.key = st1bBiKey) :
    let rows := dataVATraceV3 (eventDelta s final) ++ dataVATraceV3 (eventDelta s₂ final₂)
    (∀ row ∈ rows, ∃ va, row = (some va,1,true)) ∧
    (∀ va, (some va,1,false) ∈ rows → (some va,1,true) ∉ rows) ∧
    ∀ part, part <+ rows → ∀ addr size, (addr,size,false) ∉ part := by
  intro rows
  have allStores : ∀ row ∈ rows, ∃ va, row = (some va,1,true) := by
    intro row h
    rcases List.mem_append.mp h with a | b
    · exact gb10_sve_store_only H matched host wb aligned view p hp hit ok store row a
    · exact gb10_sve_store_only H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂ store₂ row b
  have noRead (a : Option Nat) (n : Nat) : (a,n,false) ∉ rows := by
    intro h
    obtain ⟨_,eq⟩ := allStores _ h
    cases eq
  exact ⟨allStores,fun _ h => False.elim (noRead _ _ h),
    fun _ sub a n h => noRead a n (sub.subset h)⟩

end IsaWitness.Chip.GB10
end
