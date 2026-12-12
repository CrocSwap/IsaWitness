/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.Visible
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.Visible
import all IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.Leak
set_option autoImplicit false
public section

theorem el0ReadPA_before {s t : State} (inv : TakenInv s t) {q : BitVec 64}
    (same : cfgAt t q = cfgAt s q) {pa : Nat} (hp : el0ReadPA? t q = some pa) :
    el0ReadPA? s q = some pa := by
  cases cfg : cfgAt s q with
  | none => simp [el0ReadPA?, same, cfg] at hp
  | some c =>
    cases ok : okResult (translate c (memOf t) readAccess q) with
    | none =>
      unfold readAccess at ok
      simp [el0ReadPA?, same, cfg, ok] at hp
    | some result =>
      obtain ⟨p, u⟩ := result
      obtain ⟨v, old⟩ := before_read inv cfg ok
      unfold readAccess at ok old
      simpa [el0ReadPA?, same, cfg, ok, old] using hp

theorem DescDisjoint.of_taken {s t : State} (h : DescDisjoint s) (inv : TakenInv s t)
    (same : ∀ q, cfgAt t q = cfgAt s q) : DescDisjoint t := by
  intro x y c pa hc hp a ha i hi
  rw [same] at hc
  rw [(takenInv_translate inv hc readAccess).1] at ha
  exact h x y c pa hc (el0ReadPA_before inv (same x) hp) a ha i hi

end
end IsaWitness.Std.Leak

