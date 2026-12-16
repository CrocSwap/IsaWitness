/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CallView

/-!
# [X] decompose: every real run splits into macro steps (runtime-premise plan §3, S2.1-S2.2)

Generic over the state type and the step relation (reviewer-3 R-A). `flatten`
(`Release.Export.CallView`) turns macro steps into a real run; `decompose` is the converse: EVERY
run of `step` from any state is a run of `StepWithCalls` macro steps, possibly followed by one
UNFINISHED call: the state is at a contracted `BL`, the `BL` step was taken, and the run since has
met no `CallEnd` (neither at an intermediate state nor at its last state). Safety of a caller is
universal, so it must cover every real run; this is what carries the caller's invariant over
`StepWithCalls` back to all of them.

* `runUntil_snoc`: extend a `RunUntil` by one step at its end.
* `runUntil_mono`: a `RunUntil` for a stop predicate is one for any weaker stop predicate.
* `runS_firstHit`: a run either meets `P` at some state after its start (the first such), or meets
  it nowhere after its start.
* **`decompose`** (S2.1 the no-call case, S2.2 the call case).
-/

set_option autoImplicit false
namespace IsaWitness.Release.Export.CallDecompose
open IsaWitness.Std.Cycle.Call IsaWitness.Std.UserView.Abi

@[expose] public section

/-- Extend a `RunUntil` by one step at its end: the old last state becomes intermediate, so it must
not stop (when it is not the start). -/
theorem runUntil_snoc {St : Type} {step : St → St → Prop} {stop : St → Prop} {n : Nat}
    {s u u' : St} (h : RunUntil step stop n s u) (hu : n ≠ 0 → ¬ stop u) (hs : step u u') :
    RunUntil step stop (n + 1) s u' := by
  induction h with
  | zero s => exact .succ hs (fun h => absurd rfl h) (.zero _)
  | @succ n s v t hsv hv hr ih =>
    refine .succ hsv (fun _ => ?_) (ih (fun _ => hu (Nat.succ_ne_zero _)) hs)
    cases n with
    | zero => cases hr; exact hu (Nat.succ_ne_zero _)
    | succ n => exact hv (Nat.succ_ne_zero _)

/-- A `RunUntil` for `stop` is one for any `stop'` that implies `stop`. -/
theorem runUntil_mono {St : Type} {step : St → St → Prop} {stop stop' : St → Prop}
    (hst : ∀ u, stop' u → stop u) {n : Nat} {s t : St} (h : RunUntil step stop n s t) :
    RunUntil step stop' n s t := by
  induction h with
  | zero s => exact .zero s
  | succ hs hu _ ih => exact .succ hs (fun hn h' => hu hn (hst _ h')) ih

/-- A run from `a` either meets `P` at a state after `a` (the FIRST such, `c`, `j` steps in, with
the rest of the run from `c`), or meets it at no state after `a`. -/
theorem runS_firstHit {St : Type} {step : St → St → Prop} (P : St → Prop) {m : Nat} {a b : St}
    (h : RunS step m a b) :
    (∃ j c, 0 < j ∧ j ≤ m ∧ RunUntil step P j a c ∧ P c ∧ RunS step (m - j) c b) ∨
    (RunUntil step P m a b ∧ (0 < m → ¬ P b)) := by
  induction h with
  | zero s => exact Or.inr ⟨.zero s, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | @succ m a a' b hs hr ih =>
    by_cases hP : P a'
    · exact Or.inl ⟨1, a', Nat.one_pos, Nat.succ_le_succ (Nat.zero_le _),
        .succ hs (fun h => absurd rfl h) (.zero _), hP, by simpa using hr⟩
    · rcases ih with ⟨j, c, hj, hjm, hrc, hPc, hcb⟩ | ⟨hrb, hnb⟩
      · refine Or.inl ⟨j + 1, c, Nat.succ_pos _, Nat.succ_le_succ hjm, .succ hs (fun _ => hP) hrc,
          hPc, ?_⟩
        simpa using hcb
      · refine Or.inr ⟨.succ hs (fun _ => hP) hrb, fun _ => ?_⟩
        cases m with
        | zero => cases hr; exact hP
        | succ m => exact hnb (Nat.succ_pos _)

/-- The end of a run of macro steps: the run's last state itself, or an UNFINISHED call from a
contracted `BL` at `u`: its `BL` step to `u1`, then a run from `u1` to `t` that meets no
`CallEnd` at `u1`, at any intermediate state, or at `t`. -/
def DecomposeEnd {St : Type} (step : St → St → Prop) (proj : St → CallView)
    (Terminal : St → Prop) (calls : List (VA × Σ σ : Type, CallContract σ)) (u t : St) : Prop :=
  u = t ∨
  (AtContractedBl proj calls u ∧ ∃ u1 m, step u u1 ∧ ¬ CallEnd proj Terminal u u1 ∧
    RunUntil step (CallEnd proj Terminal u) m u1 t ∧ ¬ CallEnd proj Terminal u t)

/-- **decompose** (reviewer-3 R-A; S2.1 + S2.2): every run of `step` is a run of `StepWithCalls`
macro steps followed by `DecomposeEnd`: nothing, or one unfinished call. -/
theorem decompose {St : Type} {step : St → St → Prop} {proj : St → CallView}
    {Terminal : St → Prop} {calls : List (VA × Σ σ : Type, CallContract σ)} :
    ∀ (n : Nat) (s t : St), RunS step n s t →
      ∃ k u, RunS (StepWithCalls step proj Terminal calls) k s u ∧
        DecomposeEnd step proj Terminal calls u t := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro s t hrun
  cases hrun with
  | zero => exact ⟨0, s, .zero s, Or.inl rfl⟩
  | @succ n' _ s1 _ hs hr =>
    by_cases hbl : AtContractedBl proj calls s
    · -- S2.2: the call case
      by_cases hend : CallEnd proj Terminal s s1
      · obtain ⟨k, u, hk, hu⟩ := ih n' (Nat.lt_succ_self _) s1 t hr
        exact ⟨k + 1, u, .succ (Or.inr ⟨hbl, s1, hs, Or.inl ⟨hend, rfl⟩⟩) hk, hu⟩
      · rcases runS_firstHit (CallEnd proj Terminal s) hr with
          ⟨j, c, hj, hjm, hrc, hPc, hct⟩ | ⟨hrt, hnt⟩
        · obtain ⟨k, u, hk, hu⟩ := ih (n' - j) (by omega) c t hct
          exact ⟨k + 1, u,
            .succ (Or.inr ⟨hbl, s1, hs, Or.inr ⟨hend, j, hrc, hPc⟩⟩) hk, hu⟩
        · refine ⟨0, s, .zero s, Or.inr ⟨hbl, s1, n', hs, hend, hrt, ?_⟩⟩
          cases n' with
          | zero => cases hr; exact hend
          | succ n' => exact hnt (Nat.succ_pos _)
    · -- S2.1: the no-call case
      obtain ⟨k, u, hk, hu⟩ := ih n' (Nat.lt_succ_self _) s1 t hr
      exact ⟨k + 1, u, .succ (Or.inl ⟨hbl, hs⟩) hk, hu⟩

end

end IsaWitness.Release.Export.CallDecompose
