/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAddressIntersection
public import IsaWitness.Chip.GB10.SveByteEvents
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
theorem gb10_sve_write_read_overlap {real : Type} [SailReal real]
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
    (p₂.key = ld1bBrKey ∨ p₂.key = ld1bBiKey) →
    let stores := dataVATraceV3 (eventDelta s final)
    let loads := dataVATraceV3 (eventDelta s₂ final₂)
    let xs := stores.map Prod.fst
    let ys := loads.map Prod.fst
    let common := xs.filter (fun a => decide (a ∈ ys))
    common = ys.filter (fun a => decide (a ∈ xs)) ∧
    ∀ va : Nat, some va ∈ common ↔
      (some va,1,false) ∈ stores ++ loads ∧ (some va,1,true) ∈ stores ++ loads := by
  intro store load stores loads xs ys common
  refine ⟨gb10_sve_address_intersection H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂,?_⟩
  have writeRows : ∀ r ∈ stores, ∃ a, r = (some a,1,true) := by
    intro r hr
    obtain ⟨a,wr,rfl,key⟩ := (gb10_sve_byte_events H matched host wb aligned view p hp hit ok).2 r hr
    cases wr
    · exfalso; rcases store with h | h <;> rw [h] at key <;> revert key <;> decide +kernel
    · exact ⟨a,rfl⟩
  have readRows : ∀ r ∈ loads, ∃ a, r = (some a,1,false) := by
    intro r hr
    obtain ⟨a,wr,rfl,key⟩ := (gb10_sve_byte_events H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).2 r hr
    cases wr
    · exact ⟨a,rfl⟩
    · exfalso; rcases load with h | h <;> rw [h] at key <;> revert key <;> decide +kernel
  intro va
  unfold common xs ys
  rw [List.mem_filter,decide_eq_true_eq,List.mem_append,List.mem_append]
  constructor
  · rintro ⟨hw,hr⟩
    obtain ⟨x,hx,ex⟩ := List.mem_map.mp hw
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp hr
    obtain ⟨a,rfl⟩ := writeRows x hx
    obtain ⟨b,rfl⟩ := readRows y hy
    have ha : a = va := Option.some.inj ex
    have hb : b = va := Option.some.inj ey
    subst a b
    exact ⟨.inr hy,.inl hx⟩
  · rintro ⟨hr,hw⟩
    rcases hr with h | h
    · obtain ⟨_,eq⟩ := writeRows _ h
      have dir := congrArg (fun row => row.2.2) eq
      cases dir
    rcases hw with g | g
    · exact ⟨List.mem_map.mpr ⟨_,g,rfl⟩,List.mem_map.mpr ⟨_,h,rfl⟩⟩
    · obtain ⟨_,eq⟩ := readRows _ g
      have dir := congrArg (fun row => row.2.2) eq
      cases dir

end IsaWitness.Chip.GB10
end
