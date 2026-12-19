/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Translation.ReadMapping
public import IsaWitness.Cycle.Proof.User.Translation.FlatInjRead
public import IsaWitness.Cycle.Proof.S3V2.MemState
public import IsaWitness.Cycle.Interface.UserMemFetch

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Leak IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
namespace IsaWitness.Cycle.Proof.User.Translation
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPW : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]


theorem readPA_before {s t : State} (inv : TakenInv s t) {q : BitVec 64}
    (same : cfgAt t q = cfgAt s q) {pa : Nat} (hp : Translate.el0ReadPA? t q = some pa) :
    Translate.el0ReadPA? s q = some pa := by
  cases cfg : cfgAt s q with
  | none => simp [Translate.el0ReadPA?, same, cfg] at hp
  | some c =>
    let ac : Translate.Access := { fetch := false, read := true, write := false, aligned := true }
    cases ok : okResult (translate c (memOf t) ac q) with
    | none =>
      unfold ac at ok
      simp [Translate.el0ReadPA?, same, cfg, ok] at hp
    | some result =>
      obtain ⟨p, u⟩ := result
      obtain ⟨v, old⟩ := before_data inv ac rfl cfg ok
      unfold ac at ok old
      simpa [Translate.el0ReadPA?, same, cfg, ok, old] using hp

theorem read_map_taken {s t : State} (inv : TakenInv s t)
    (same : ∀ x, cfgAt t x = cfgAt s x) :
    (ReadDescDisjoint s → ReadDescDisjoint t) ∧
    ∀ P, ReadPAInjOn s P → ReadPAInjOn t P := by
  constructor
  · intro h x y c pa cy px a ha
    rw [same] at cy
    rw [(takenInv_translate' inv cy ⟨false, true, false, true⟩).1] at ha
    exact h x y c pa cy (readPA_before inv (same x) px) a ha
  · intro P h x hx y pa px py
    exact h x hx y pa (readPA_before inv (same x) px) (readPA_before inv (same y) py)

theorem read_map_call {s t : State} {W : Footprint} (inv : ExecInvW W s t) :
    (ReadDescDisjoint s → ReadDescDisjoint t) ∧
    ∀ P, ReadPAInjOn s P → ReadPAInjOn t P :=
  read_map_taken inv.1.1.2.2.2.2.2 inv.1.1.2.2.2.2.1

end IsaWitness.Cycle.Proof.User.Translation
