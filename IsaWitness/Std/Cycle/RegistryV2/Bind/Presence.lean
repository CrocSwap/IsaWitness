/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.QueryWord
public import IsaWitness.Std.Cycle.RegistryV2.Bind.PinnedFacts
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Partition
public import IsaWitness.Std.Cycle.RegistryV2.Tools.Word
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open IsaWitness.Std.Cycle IsaWitness.Std.RegistryV2.Sve
namespace Bind

open IsaWitness.Std.Cycle.Proof

private theorem select_keys {q : RetryQuery} {k : Key model}
    (h : sveSearch q = some k) : k ∈ keys := by
  cases q with
  | initial w =>
    change firstActive w (-1) (patterns.map Pattern.clause) = some k at h
    obtain ⟨p, hp, _, rfl⟩ := pattern_selected h
    exact pattern_key hp
  | above w floor =>
    change firstActive w floor (patterns.map Pattern.clause) = some k at h
    obtain ⟨p, hp, _, rfl⟩ := pattern_selected h
    exact pattern_key hp

/-- The combined classifier has a payload at every hit except precisely
the unchanged V1 unsupported key. No assertion that reaching it is safe. -/
theorem present_iff {q : RetryQuery} {k : Key model}
    (hit : (keyedDecoder Empty pinnedGroup true).select q = some k) :
    (∃ e, lookup (both pinnedGroup fullInventory bundle) k = some e) ↔
      k ≠ legacyKey pinnedGroup Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary» := by
  let fs := Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»
  have inj := legacyKey_injective pinnedGroup
  constructor
  · rintro ⟨e, he⟩ eq
    subst k
    unfold both at he
    rw [installed_lookup inj] at he
    have missing : fullInventory fs = none := rfl
    rw [missing] at he
    cases he
  · intro allowed
    cases h : retryDecoder.select q with
    | none =>
      have sel : sveSearch q = some k := by simpa [keyedDecoder, h] using hit
      exact installed bundle (select_keys sel)
    | some f =>
      have eq : legacyKey pinnedGroup f = k := by simpa [keyedDecoder, h] using hit
      subst k
      have ok : f ∉ Forms.unsupported := by
        intro bad
        have ef : f = fs := List.mem_singleton.mp bad
        exact allowed (congrArg (legacyKey pinnedGroup) ef)
      have found : (fullInventory f).isSome = true := Forms.table_total f ok
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp found
      unfold both
      rw [installed_lookup inj, hw]
      exact ⟨legacyEntry pinnedGroup f w, rfl⟩

/-- Consume only the readiness and word geometry of the selected payload.
All policy and effect proofs come from the same pinned registration. -/
theorem pinned_run {q : RetryQuery} {k : Key model} {s : State}
    (hit : (keyedDecoder Empty pinnedGroup true).select q = some k)
    (allowed : k ≠ legacyKey pinnedGroup Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»)
    (entry : ∀ e, lookup (both pinnedGroup fullInventory bundle) k = some e →
      WordEntry e q.word s) :
    ∃ e, lookup (both pinnedGroup fullInventory bundle) k = some e ∧
      WordResult e q.word s ∧ Effects e.program := by
  obtain ⟨e, he⟩ := (present_iff hit).mpr allowed
  have all := registeredWord pinned_facts he (entry e he)
  exact ⟨e, he, all.1, all.2.1⟩

end Bind

end
end IsaWitness.Std.RegistryV2
