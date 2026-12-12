/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAddressOrderIff
public import IsaWitness.Chip.GB10.SveTraceSpan
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_address_witness {real : Type} [SailReal real]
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
    let xs := (dataVATraceV3 (eventDelta s final)).map Prod.fst
    let ys := (dataVATraceV3 (eventDelta s₂ final₂)).map Prod.fst
    xs ≠ ys → ∃ va : Nat, (some va ∈ xs ∧ some va ∉ ys) ∨ (some va ∈ ys ∧ some va ∉ xs) := by
  intro xs ys different
  have iff := gb10_sve_address_order_iff H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  obtain ⟨base,wr,l⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  obtain ⟨base₂,wr₂,r⟩ := gb10_sve_trace_span H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  apply Classical.byContradiction
  intro no
  apply different
  apply iff.mpr
  intro a
  cases a with
  | none =>
    constructor
    · intro h
      obtain ⟨row,hr,e⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp (l.subset hr)
      contradiction
    · intro h
      obtain ⟨row,hr,e⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp (r.subset hr)
      contradiction
  | some va =>
    constructor
    · intro h
      exact Classical.byContradiction fun miss => no ⟨va,.inl ⟨h,miss⟩⟩
    · intro h
      exact Classical.byContradiction fun miss => no ⟨va,.inr ⟨h,miss⟩⟩

end IsaWitness.Chip.GB10
end
