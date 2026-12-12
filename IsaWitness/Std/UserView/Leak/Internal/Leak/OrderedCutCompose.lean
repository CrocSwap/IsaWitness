/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutDefs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
@[expose] public section

theorem MemDoneCut.empty {s t : State} (he : t.events = s.events)
    (hv : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b, Translate.el0ReadByte? t q = some b →
      Translate.el0ReadByte? s q = some b) : MemDoneCut s t [] [] := by
  refine ⟨⟨[], by simp [he]⟩, Nat.le_refl _, ?_, rfl, hv⟩
  have hz : runBytes s t = [] := by simpa [runBytes, eventDelta, he] using runBytes_self s
  simp [hz, accBytes]

theorem MemAbortCut.suffix {s t : State} {L n wr} (h : MemAbortCut s t L n wr)
    (K : List (Bool × BitVec 64 × Nat)) : MemAbortCut s t (L ++ K) n wr := by
  have lt := h.2
  have len : n < (accBytes (L ++ K)).length := by rw [accBytes_split, List.length_append]; omega
  have eq : (accBytes (L ++ K)).take n = (accBytes L).take n := by
    rw [accBytes_split, List.take_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt lt), List.take_zero, List.append_nil]
  exact ⟨⟨h.1.events, Nat.le_of_lt len, by rw [eq]; exact h.1.bytes, by rw [eq]; exact h.1.order, h.1.frame⟩, len⟩

theorem OrderedCut.prepend {s u : State} {r L K ws vs} (hd : MemDoneCut s u L ws)
    (hc : OrderedCut u r K vs) : OrderedCut s r (L ++ K) (ws ++ vs) := by
  cases r with
  | ok => exact hd.trans hc
  | error =>
    obtain ⟨he, n, wr, ha, rest, rfl⟩ := hc
    exact ⟨he, _, _, ha.after_done hd, rest, List.append_assoc ..⟩

theorem OrderedCut.before {s u : State} {r K vs} (hd : MemDoneCut s u [] [])
    (hc : OrderedCut u r K vs) : OrderedCut s r K vs :=
  OrderedCut.prepend hd hc

end
end IsaWitness.Std.Leak
