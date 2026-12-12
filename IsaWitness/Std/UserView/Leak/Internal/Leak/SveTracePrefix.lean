/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV3Compat
public import IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted

open Sail ArmFull ArmFull.Functions IsaWitness.Std.Forms.Sve.Bytes
namespace IsaWitness.Std.Leak
set_option autoImplicit false
public section

variable {α : Type} {call : Nat → SailM α} {is : List Nat} {s t : State}
  {e : Sail.Error exception} {I : State → Prop} {row : Nat → Option Nat × Nat × Bool}

/-- An active byte contributes one ordered observation. The invariant is
needed only at reached states and the step only for active indices. -/
theorem sve_completed_trace (h : Completed call is s t) (init : I s)
    (step : ∀ i ∈ is, ∀ u v w, I u → call i u = .ok v w →
      I w ∧ EventsPrefix u w ∧ dataVATraceV3 (eventDelta u w) = [row i]) :
    I t ∧ EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = is.map row := by
  induction h with
  | nil s =>
    refine ⟨init, .refl s, ?_⟩
    rw [eventDelta_of_append (s := s) (t := s) (δ := []) (by simp)]
    exact dataVATraceV3_nil
  | @cons i tail s v u t ok _ ih =>
    obtain ⟨inv, pre, obs⟩ := step i (by simp) s v u init ok
    obtain ⟨last, post, rest⟩ := ih inv (fun j hj => step j (List.mem_cons_of_mem _ hj))
    refine ⟨last, pre.trans post, ?_⟩
    rw [pre.eventDelta_append post, dataVATraceV3_append, obs, rest]
    rfl

/-- Keep the actual failing call's events, including any walk or exception.
No observation from a later lane is included. -/
theorem sve_fault_trace (h : FirstFault call is s e t) (init : I s)
    (step : ∀ i ∈ is, ∀ u v w, I u → call i u = .ok v w →
      I w ∧ EventsPrefix u w ∧ dataVATraceV3 (eventDelta u w) = [row i])
    (abort : ∀ i ∈ is, ∀ u, I u → call i u = .error e t → EventsPrefix u t) :
    ∃ done i rest u, is = done ++ i :: rest ∧ Completed call done s u ∧ I u ∧
      call i u = .error e t ∧ EventsPrefix s t ∧
      dataVATraceV3 (eventDelta s t) = done.map row ++ dataVATraceV3 (eventDelta u t) := by
  obtain ⟨done, i, rest, u, rfl, prefixOk, fail⟩ := h
  obtain ⟨inv, pre, obs⟩ := sve_completed_trace (row := row) prefixOk init
    (fun j hj => step j (List.mem_append_left _ hj))
  have post := abort i (by simp) u inv fail
  refine ⟨done, i, rest, u, rfl, prefixOk, inv, fail, pre.trans post, ?_⟩
  rw [pre.eventDelta_append post, dataVATraceV3_append, obs]

end
end IsaWitness.Std.Leak
