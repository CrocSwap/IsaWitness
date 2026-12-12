/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FlatDescTaken
public import IsaWitness.Std.UserView.Leak.FlatWritePA
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Flat.FlatDefs
public import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import IsaWitness.Std.Arch.Fetch.FetchLocal
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem before_data {s t : State} (inv : TakenInv s t) (ac : Translate.Access) (nf : ac.fetch = false) {q : BitVec 64} {c : Cfg}
    (cfg : cfgAt s q = some c) {pa : Nat} {u : Option LeafUpdate}
    (ok : okResult (translate c (memOf t) ac q) = some (pa, u)) :
    ∃ v, okResult (translate c (memOf s) ac q) = some (pa, v) := by
  obtain ⟨x, y, z, one⟩ := okResult_singleton _ pa u ok
  obtain ⟨a, ha, eq⟩ := (takenInv_translate inv cfg ac).2
    ⟨.ok pa x y z, u⟩ (by rw [one]; exact List.mem_singleton_self _) pa x y z rfl
  rcases dataTranslation_cases c (memOf s) ac q nf with ⟨b, _, _, _, _, one', _⟩ | bad
  · rw [one', List.mem_singleton] at ha
    subst b
    obtain ⟨out, upd⟩ := a
    change out = _ at eq
    subst out
    exact ⟨upd, by unfold okResult; rw [one']⟩
  · obtain ⟨_, _, fail⟩ := bad a ha
    rw [fail] at eq
    cases eq


public section

theorem el0WritePA_before {s t : State} (inv : TakenInv s t) {q : BitVec 64}
    (same : cfgAt t q = cfgAt s q) {pa : Nat} (hp : el0WritePA? t q = some pa) :
    el0WritePA? s q = some pa := by
  cases cfg : cfgAt s q with
  | none => simp [el0WritePA?, same, cfg] at hp
  | some c =>
    let ac : Translate.Access := { fetch := false, read := false, write := true, aligned := true }
    cases ok : okResult (translate c (memOf t) ac q) with
    | none =>
      unfold ac at ok
      simp [el0WritePA?, same, cfg, ok] at hp
    | some result =>
      obtain ⟨p, u⟩ := result
      obtain ⟨v, old⟩ := before_data inv ac rfl cfg ok
      unfold ac at ok old
      simpa [el0WritePA?, same, cfg, ok, old] using hp

theorem El0PAInjOn.of_taken {s t : State} {S : BitVec 64 → Prop}
    (h : El0PAInjOn s S) (inv : TakenInv s t) (same : ∀ q, cfgAt t q = cfgAt s q) :
    El0PAInjOn t S := by
  intro x hx y p ex ey
  exact h x hx y p (el0ReadPA_before inv (same x) ex) (el0ReadPA_before inv (same y) ey)

/-- Transport the deployment's writable domain even though its translation
test is evaluated at the new state. -/
theorem El0PAInjOn.writable_of_taken {s t : State} {S : BitVec 64 → Prop}
    (h : El0PAInjOn s (fun x => S x ∧ (el0WritePA? s x).isSome))
    (inv : TakenInv s t) (same : ∀ q, cfgAt t q = cfgAt s q) :
    El0PAInjOn t (fun x => S x ∧ (el0WritePA? t x).isSome) := by
  intro x hx
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hx.2
  exact h.of_taken inv same x
    ⟨hx.1, Option.isSome_iff_exists.mpr ⟨p, el0WritePA_before inv (same x) hp⟩⟩

end
end IsaWitness.Std.Leak
