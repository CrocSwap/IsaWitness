/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Application
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack.Computed
open Bridge Conformance
set_option autoImplicit false

/-- For comparison only. A precise answer may exclude a fallback access or set its bit. -/
structure Resolution (T : RunTrace) where
  unknown : Nat → Bool
  answer : Nat → Option Bool
  weak : ∀ i k l, marks T i = some (k,l) → unknown k = true → l = false

def precise {T : RunTrace} (r : Resolution T) :=
  resolve (marks T) r.unknown r.answer

variable {C : ChipMemConfig} {runs : Runs} {rs : RunTrace → Prop}
  {v : Variant} {T : RunTrace} {t : Nat → Nat} {bs : Nat → List BarrierKind}

/-- Fallback accepts every MT run accepted with precise answers. -/
theorem fallback_MT (r : ∀ T, Resolution T)
    (h : ∀ T t, runs T t → Allowed C.variant (mt T.toIface t) (precise (r T))) :
    MT C runs :=
  fun T t p => fallback_allowed _ _ (r T).weak (h T t p)

/-- Fallback preserves atomic boundary order. -/
theorem fallback_MTA (r : ∀ T, Resolution T)
    (h : ∀ T t, runs T t → Ordered C.variant (mt T.toIface t) (precise (r T))
      (atomicBoundaryOrderMT T.toIface)) : MTA C runs :=
  fun T t p => fallback_ordered _ _ (r T).weak (h T t p)

/-- Fallback preserves all agent boundaries. -/
theorem fallback_MTB (r : ∀ T, Resolution T)
    (h : ∀ T t, runs T t → Ordered C.variant (mt T.toIface t) (precise (r T))
      (boundaryOrderMT T.toIface t)) : MTB C runs :=
  fun T t p => fallback_ordered _ _ (r T).weak (h T t p)

/-- Fallback keeps the exclusive graph, including its extra pairing edges. -/
theorem fallback_MTX (r : ∀ T, Resolution T)
    (h : ∀ T t, runs T t → Allowed C.variant (exclusive T.toIface t) (precise (r T))) :
    MTX C runs :=
  fun T t p => fallback_any _ _ (r T).weak (h T t p)

/-- Fallback preserves the single-user boundary order. -/
theorem fallback_V2B (r : ∀ T, Resolution T)
    (h : ∀ T, rs T → Ordered C.variant (single T.toIface) (precise (r T))
      (boundaryOrder T.toIface)) : V2B C rs :=
  fun T p => fallback_ordered _ _ (r T).weak (h T p)

/-- Barrier events are unmarked under both the precise and the fallback interpretation. -/
theorem fallback_BarRun (r : Resolution T)
    (h : WriteBack.BarRun v T.toIface t bs (precise r)) : BarRun v T t bs := by
  have e : barFacts (bs := bs) (precise r) =
      resolve (barFacts (bs := bs) (marks T)) r.unknown r.answer := by
    funext i; cases i <;> rfl
  obtain ⟨hb,ho⟩ := h
  rw [e] at ho
  refine ⟨hb,fallback_ordered _ _ ?_ ho⟩
  intro i k l u
  cases i with
  | mem i => exact r.weak i k l u
  | bar => contradiction

/-- Quiet MT runs are exactly the old logged runs. -/
theorem quiet_MT_iff (q : ∀ T t, runs T t → Quiet (mt T.toIface t)) :
    MT C runs ↔ ∀ T t, runs T t → Old C.variant (mt T.toIface t) :=
  computed_quiet_iff C runs q

/-- Quiet runs recover the logged atomic-boundary premise. -/
theorem quiet_MTA_iff (q : ∀ T t, runs T t → Quiet (mt T.toIface t)) :
    MTA C runs ↔ ∀ T t, runs T t → OldOrdered C.variant (mt T.toIface t)
      (atomicBoundaryOrderMT T.toIface) :=
  ⟨fun h T t p => (quiet_ordered (q T t p)).mp (h T t p),
   fun h T t p => ordered_of_old (h T t p)⟩

/-- Quiet runs recover the logged all-agent boundary premise. -/
theorem quiet_MTB_iff (q : ∀ T t, runs T t → Quiet (mt T.toIface t)) :
    MTB C runs ↔ ∀ T t, runs T t → OldOrdered C.variant (mt T.toIface t)
      (boundaryOrderMT T.toIface t) :=
  ⟨fun h T t p => (quiet_ordered (q T t p)).mp (h T t p),
   fun h T t p => ordered_of_old (h T t p)⟩

/-- Exclusive pairing changes neither the atomic reads nor their atomic partners. -/
theorem quiet_MTX_iff (q : ∀ T t, runs T t → Quiet (mt T.toIface t)) :
    MTX C runs ↔ ∀ T t, runs T t → Old C.variant (exclusive T.toIface t) :=
  ⟨fun h T t p => (quiet_iff (b := exclusive T.toIface t) (q T t p)).mp (h T t p),
   fun h T t p => old_allowed (h T t p)⟩

/-- Removing the thread assignment leaves the test for quietness unchanged. -/
theorem quiet_V2B_iff (q : ∀ T, rs T → Quiet (mt T.toIface (fun _ => 0))) :
    V2B C rs ↔ ∀ T, rs T → OldOrdered C.variant (single T.toIface) (boundaryOrder T.toIface) :=
  ⟨fun h T p => (quiet_ordered (b := single T.toIface) (q T p)).mp (h T p),
   fun h T p => ordered_of_old (h T p)⟩

/-- Adding barriers preserves quietness and the original barrier placement condition. -/
theorem quiet_BarRun_iff (q : Quiet (mt T.toIface t)) :
    BarRun v T t bs ↔ BarsOnCycles T.toIface bs ∧
      OldOrdered v (bar T.toIface t bs) (atomicBoundaryOrderMTB T.toIface bs) := by
  have qb : Quiet (bar T.toIface t bs) := by
    intro i hr ha
    cases i with
    | bar => exact (Bool.false_ne_true ha).elim
    | mem i =>
      obtain ⟨w,hw⟩ := q i hr ha
      exact ⟨.mem w,hw⟩
  exact and_congr Iff.rfl (quiet_ordered qb)

end IsaWitness.Release.WriteBack.Computed
