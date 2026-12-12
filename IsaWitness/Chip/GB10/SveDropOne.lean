/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveAddressSubset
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
open scoped List

theorem gb10_sve_drop_one {real : Type} [SailReal real]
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
    ∀ va : Nat, some va ∉ xs →
      (∀ a, a ∈ ys ↔ a = some va ∨ a ∈ xs) →
      ys.erase (some va) = xs ∧ ys.length = xs.length + 1 := by
  intro xs ys va missing extra
  have incl : xs ⊆ ys := fun {a} h => (extra a).mpr (.inr h)
  have sub := (gb10_sve_address_subset H matched host wb aligned view p hp hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂).mp incl
  change xs <+ ys at sub
  have erased := sub.erase (some va)
  rw [List.erase_of_not_mem missing] at erased
  let R := fun a b : Option Nat =>
    let d := (BitVec.ofNat 64 (b.getD 0) - BitVec.ofNat 64 (a.getD 0)).toNat
    0 < d ∧ d ≤ 15
  have right : ys.Pairwise R := List.pairwise_map.mpr
    (gb10_sve_trace_distance H₂ matched₂ host₂ wb₂ aligned₂ view₂ p₂ hp₂ hit₂ ok₂)
  have unique : ys.Nodup := right.imp (by
    intro x y h eq
    subst y
    have pos := h.1
    rw [BitVec.sub_self] at pos
    exact Nat.lt_irrefl 0 pos)
  have rev : ys.erase (some va) ⊆ xs := by
    rw [unique.erase_eq_filter]
    intro a ha
    obtain ⟨mem,ne⟩ := List.mem_filter.mp ha
    exact ((extra a).mp mem).resolve_left (by simpa using ne)
  have len := (unique.erase (some va)).length_le_of_subset rev
  have result := erased.eq_of_length (Nat.le_antisymm erased.length_le len)
  refine ⟨result.symm,?_⟩
  have seen := (extra (some va)).mpr (.inl rfl)
  have pos := List.length_pos_of_mem seen
  rw [result,List.length_erase_of_mem seen]
  omega

end IsaWitness.Chip.GB10
end
