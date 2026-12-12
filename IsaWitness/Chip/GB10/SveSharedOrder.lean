/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAddressIntersection
open scoped List
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_shared_order {real : Type} [SailReal real]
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
    ∀ a b, a ∈ xs → b ∈ xs → a ∈ ys → b ∈ ys → ([a,b] <+ xs ↔ [a,b] <+ ys) := by
  intro xs ys a b ax bx ay bys
  have common : xs.filter (fun v => decide (v ∈ ys)) = ys.filter (fun v => decide (v ∈ xs)) :=
    gb10_sve_address_intersection H matched host wb aligned view p hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂
  constructor
  · intro h
    have pair := h.filter (fun v => decide (v ∈ ys))
    rw [common] at pair
    simp only [List.filter_cons,ay,bys,decide_true,ite_true,List.filter_nil] at pair
    exact pair.trans List.filter_sublist
  · intro h
    have pair := h.filter (fun v => decide (v ∈ xs))
    rw [← common] at pair
    simp only [List.filter_cons,ax,bx,decide_true,ite_true,List.filter_nil] at pair
    exact pair.trans List.filter_sublist

end IsaWitness.Chip.GB10
end
