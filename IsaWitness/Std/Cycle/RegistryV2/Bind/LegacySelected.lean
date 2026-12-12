/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Presence
public import IsaWitness.Std.Cycle.RegistryV2.Bind.Preserve
import all IsaWitness.Std.Cycle.AllForms.Defs
import all IsaWitness.Std.Cycle.Defs.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs

open IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.RegistryV2.Bind
set_option autoImplicit false
public section

open IsaWitness.Std.Cycle.Proof IsaWitness.Std.RegistryV2.Sve

variable {q : RetryQuery} {f : Form} {s : State}

/-- On legacy keys the combined classifier has exactly the old selection,
both on the first pass and above any SEE floor. -/
theorem legacy_selected_iff :
    (keyedDecoder Empty pinnedGroup true).select q = some (legacyKey pinnedGroup f) ↔
      retryDecoder.select q = some f := by
  constructor
  · intro hit
    cases sel : retryDecoder.select q with
    | some g =>
      have eq : legacyKey pinnedGroup g = legacyKey pinnedGroup f := by
        simpa [keyedDecoder, sel] using hit
      exact congrArg some (legacyKey_injective pinnedGroup eq)
    | none =>
      have sve : sveSearch q = some (legacyKey pinnedGroup f) := by
        simpa [keyedDecoder, sel] using hit
      exfalso
      apply legacyKey_outside pinnedGroup (mem_domain f)
      cases q <;> simp only [sveSearch] at sve <;>
        obtain ⟨p, hp, _, eq⟩ := pattern_selected sve <;>
        exact eq ▸ pattern_key hp
  · intro sel
    simp [keyedDecoder, sel]

theorem legacy_selected_matches
    (hit : (keyedDecoder Empty pinnedGroup true).select q = some (legacyKey pinnedGroup f)) :
    matchesForm f q.word = true := by
  have sel := legacy_selected_iff.mp hit
  cases q with
  | initial w =>
    rw [select_initial] at sel
    have hm := List.find?_some sel
    exact hm
  | above w floor =>
    rw [select_above] at sel
    have hm := List.find?_some sel
    simp only [Bool.and_eq_true] at hm
    exact hm.2

/-- A legacy classifier hit supplies the mask and excludes all reserved cubes. -/
theorem legacy_wordEntry
    (hit : (keyedDecoder Empty pinnedGroup true).select q = some (legacyKey pinnedGroup f))
    (hs : UserReady f s) (e : Entry (legacyKey pinnedGroup f))
    (row : lookup (both pinnedGroup fullInventory bundle) (legacyKey pinnedGroup f) = some e) :
    WordEntry e q.word s := by
  have hm := legacy_selected_matches hit
  simp only [matchesForm, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hm
  unfold both at row
  rw [installed_lookup (legacyKey_injective pinnedGroup)] at row
  obtain ⟨w, _, rfl⟩ := Option.map_eq_some_iff.mp row
  exact ⟨hm.1, hm.2, (ready_iff model (pinnedGroup f)).mpr hs⟩

/-- Use the actual selected word, requiring only legacy readiness and the old scope. -/
theorem legacy_selected_run
    (hit : (keyedDecoder Empty pinnedGroup true).select q = some (legacyKey pinnedGroup f))
    (ok : f ≠ Form.«fsqrt_float_aarch64_instrs_float_arithmetic_unary»)
    (hs : UserReady f s) :
    ∃ e, lookup (both pinnedGroup fullInventory bundle) (legacyKey pinnedGroup f) = some e ∧
      WordResult e q.word s ∧ Effects e.program :=
  pinned_run hit (fun eq => ok (legacyKey_injective pinnedGroup eq)) (legacy_wordEntry hit hs)

end
end IsaWitness.Std.RegistryV2.Bind
