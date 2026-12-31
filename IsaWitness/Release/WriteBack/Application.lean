/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.ComputedQuiet
public import IsaWitness.Release.WriteBack.Relax
public import IsaWitness.Release.WriteBack.Replay
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack.Computed
open Bridge Bridge.Thread
set_option autoImplicit false

/-- A hypothetical precise answer may exclude a whole access or give it either strength. -/
def resolve {E : Type} (f : Failures E) (unknown : Nat → Bool)
    (answer : Nat → Option Bool) : Failures E := fun i =>
  (f i).bind fun (k,l) =>
    if unknown k then (answer k).map (k,·) else some (k,l)

/-- Restoring fallback both adds only fresh groups and clears Release access by access. -/
theorem resolution {E : Type} (f : Failures E) (unknown : Nat → Bool)
    (answer : Nat → Option Bool)
    (weak : ∀ i k l, f i = some (k,l) → unknown k = true → l = false) :
    Fresh (resolve f unknown answer) f ∧ relax (resolve f unknown answer) f unknown = f := by
  let g := resolve f unknown answer
  have eq : relax g f unknown = f := by
    funext i
    cases e : f i with
    | none => simp [relax,g,resolve,e]
    | some p =>
      obtain ⟨k,l⟩ := p
      cases u : unknown k with
      | false => simp [relax,g,resolve,e,u]
      | true =>
        have hl := weak i k l e u
        cases a : answer k <;> simp [relax,g,resolve,e,u,a,hl]
  have fresh : Fresh g f := by
    intro i k l e j u q
    obtain ⟨b,eb⟩ : ∃ b, f j = some (k,b) := by
      cases hj : f j with
      | none => simp [hj] at q
      | some p =>
        simp [hj] at q
        exact ⟨p.2,by rw [← q]⟩
    have zero : unknown k = true ∧ answer k = none := by
      cases uk : unknown k <;> cases ak : answer k <;>
        simp [g,resolve,eb,uk,ak] at u ⊢
    obtain ⟨uk,ak⟩ := zero
    cases hi : f i with
    | none => simp [g,resolve,hi] at e
    | some p =>
      obtain ⟨a,b⟩ := p
      by_cases ha : a = k
      · simp [g,resolve,hi,ha,uk,ak] at e
      · cases ua : unknown a <;> cases aa : answer a <;>
          simp [g,resolve,hi,ha,ua,aa] at e
  exact ⟨fresh,eq⟩

theorem fallback_any {E : Type} {b : CandidateExec E} {f : Failures E} {v : Variant}
    (unknown : Nat → Bool) (answer : Nat → Option Bool)
    (weak : ∀ i k l, f i = some (k,l) → unknown k = true → l = false)
    (h : Allowed v b (resolve f unknown answer)) : Allowed v b f := by
  obtain ⟨fresh,eq⟩ := resolution f unknown answer weak
  exact eq ▸ relax_allowed fresh unknown h

/-- Fallback preserves every ordered outcome on every skeleton. -/
theorem fallback_ordered {E : Type} {b : CandidateExec E} {f : Failures E} {v : Variant}
    {rel : Rel E} (unknown : Nat → Bool) (answer : Nat → Option Bool)
    (weak : ∀ i k l, f i = some (k,l) → unknown k = true → l = false)
    (h : Ordered v b (resolve f unknown answer) rel) : Ordered v b f rel := by
  obtain ⟨fresh,eq⟩ := resolution f unknown answer weak
  exact eq ▸ relax_ordered fresh unknown h

/-- For any resolution of unknown whole accesses, fallback preserves all allowed outcomes. -/
theorem fallback_allowed {T : RunTrace} {t : Nat → Nat} {v : Variant}
    (unknown : Nat → Bool) (answer : Nat → Option Bool)
    (weak : ∀ i k l, marks T i = some (k,l) → unknown k = true → l = false)
    (h : Allowed v (mt T.toIface t) (resolve (marks T) unknown answer)) :
    Allowed v (mt T.toIface t) (marks T) := by
  exact fallback_any unknown answer weak h

open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Kit.Closure (M St)

/-- Replay uses the very same computed marks for conformance and every user obligation. -/
theorem replay {α : Type} (p : M α) (hp : ReadLogged p) (T : RunTrace)
    {C : ChipMemConfig} {runs : Runs} {thr : Nat → Nat}
    (h : MTA C runs) (run : runs T thr)
    (u : UserCondition C.variant T.toIface thr (marks T))
    (hcov : ∀ x, RunStep.cycle x ∈ T.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, RunStep.cycle x ∈ T.steps → ∀ e ∈ x.log, InRange e)
    (i : Nat) (x : HwTrace) (hst : T.steps[i]? = some (.cycle x))
    (s0 : St) (m' : Mem)
    (hlog : newEvents {s0 with mem := m'} (p {s0 with mem := m'}) = x.log)
    (hobs : (bytesOfLog armCls x.log m' 0 0).map rv = obsList x)
    (hside : Side armCls m' (memAt T i) x.log) :
    p {s0 with mem := memAt T i} = withMem (memAt T (i + 1)) (p {s0 with mem := m'}) ∧
      newEvents {s0 with mem := memAt T i} (p {s0 with mem := memAt T i}) = x.log :=
  WriteBack.replay p hp T (h T thr run) u hcov hrange i x hst s0 m' hlog hobs hside
end IsaWitness.Release.WriteBack.Computed
