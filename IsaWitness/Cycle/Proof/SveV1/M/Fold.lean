/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.M
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.Cycle.Proof.SveV1.M.Bounds

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
set_option autoImplicit false

variable {trace : VATrace} {s t u : State} {p : BytePlan} {store : Bool}
  {ids js done : List Nat} {pending : Option Nat} {i : Nat}
  {pass fault : Nat → State → State → Prop}

theorem Observed.append (facts : TraceFacts trace)
    (a : Observed trace s t p store ids) (b : Observed trace t u p store js) :
    Observed trace s u p store (ids ++ js) := by
  obtain ⟨xs, hx, ex⟩ := a
  obtain ⟨ys, hy, ey⟩ := b
  refine ⟨xs ++ ys, by rw [hy, hx, List.append_assoc], ?_⟩
  simp only [facts.append, ex, ey, BytePlan.rows, List.map_append]

/-- Walk events need only project to the empty trace. The data event is the actual
SVE byte and can carry either streaming bit or tag. -/
theorem observedByte (facts : TraceFacts trace) (a : ByteAccess)
    (va : a.va = p.va i) (dir : a.store = store)
    (walk : List Event) (quiet : trace walk = [])
    (log : t.events.toList = s.events.toList ++ (walk ++ [a.event])) :
    Observed trace s t p store [i] := by
  refine ⟨walk ++ [a.event], log, ?_⟩
  rw [facts.append, quiet, List.nil_append]
  have h := facts.bytes [a]
  simp only [List.map_cons, List.map_nil, va, dir] at h
  exact h

/-- The attempt that raises a fault may log a walk but contributes no completed byte. -/
theorem observedFold (facts : TraceFacts trace)
    (step : ∀ {i s t}, pass i s t → Observed trace s t p store [i])
    (stop : ∀ {i s t}, fault i s t → Observed trace s t p store [])
    (run : ByteFold pass fault ids s t done pending) : Observed trace s t p store done := by
  induction run with
  | done s => exact ⟨[], by simp, facts.bytes []⟩
  | stop h => exact stop h
  | next h _ ih => exact Observed.append facts (step h) ih

theorem observedStrictCut (fold : FoldFacts)
    (run : ByteFold pass fault p.lanes s t done (some i))
    (obs : Observed trace s t p store done) :
    ∃ n < p.lanes.length, p.lanes[n]? = some i ∧
      Observed trace s t p store (p.lanes.take n) := by
  obtain ⟨rest, eq⟩ := fold.strictCut run
  refine ⟨done.length, ?_, ?_, ?_⟩
  · rw [eq, List.length_append, List.length_cons]
    omega
  · rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [eq, List.take_left]
    exact obs

theorem faultOfFold (fold : FoldFacts)
    (run : ByteFold pass fault p.lanes s t done (some i))
    (obs : Observed trace s t p store done) :
    TransferFault trace s t p store := by
  obtain ⟨rest, eq⟩ := fold.strictCut run
  exact .inr ⟨done, i, rest, eq, obs⟩

/-- The bound is strict even if the pending lane would have been the last active one. -/
theorem TransferFault.strict (run : TransferFault trace s t p store) (vl : p.vlBits = 128) :
    ∃ δ, t.events.toList = s.events.toList ++ δ ∧ (trace δ).length < 16 ∧
      (1 < p.stride → (trace δ).length < 8) := by
  rcases run with ⟨δ, eq, rows⟩ | ⟨ds, j, rest, lanes, δ, eq, rows⟩
  · refine ⟨δ, eq, ?_, ?_⟩
    · rw [rows]; exact Nat.zero_lt_succ _
    · intro _; rw [rows]; exact Nat.zero_lt_succ _
  · obtain ⟨small, wide⟩ := p.laneBound vl
    refine ⟨δ, eq, ?_⟩
    rw [rows, BytePlan.rows, List.length_map]
    rw [lanes, List.length_append, List.length_cons] at small wide
    omega

end IsaWitness.Std.SveV1
