/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Computed
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open Bridge Bridge.Thread Conformance
set_option autoImplicit false

/-- A missing decode never suppresses a candidate write or adds a Release edge. -/
theorem fallback (n : Nat) (x : Bridge.HwTrace) (i : Fin x.bs.length)
    (a : x.bs[i.val].atomic = true) (r : x.bs[i.val].isWrite = false)
    (p : partner x x.bs[i.val].acc = false) (d : (fetched x).bind decodeRelease = none) :
    byteMark n x i = some (accessId n x.bs[i.val].acc,false) := by
  simp [byteMark,a,r,p,d]

def Paired (n : Nat) (s : HwRunStep) (e : s.evType) : Prop :=
  (stepBaseEv n s e).isR = true → (stepBaseEv n s e).isAtomic = true →
  ∃ w, stepCycleRel (fun tr => tr.base.amo) s e w

theorem paired_none (n : Nat) (s : RunStep) (e : s.toIface.evType)
    (q : Paired n s.toIface e) : stepMarks n s e = none := by
  cases s with
  | atomic => rfl
  | cycle x =>
    obtain ⟨i,h⟩ := e
    cases i with
    | inr => rfl
    | inl k =>
      change byteMark n x k = none
      by_cases a : x.bs[k.val].atomic = true
      · cases r : x.bs[k.val].isWrite with
        | true => simp [byteMark,r]
        | false =>
          have p := q (by simp [stepBaseEv, RunStep.toIface, Bridge.toIface, toExec, evOf,
            Event.isR,r]) (by simp [stepBaseEv, RunStep.toIface, Bridge.toIface, toExec,
              evOf,Event.isR,r,a])
          obtain ⟨⟨w,_⟩,hp⟩ := p
          change rmwB (.inl k : BEv x.bs) w at hp
          obtain ⟨i,j,hi,_,u⟩ := hp
          cases hi
          have pair : partner x x.bs[k.val].acc = true := decide_eq_true ⟨k,j,rfl,u⟩
          simp [byteMark,pair]
      · simp [byteMark,a]

theorem cast_none (n : Nat) (s : RunStep) (u : HwRunStep) (h : u = s.toIface)
    (e : u.evType) (q : Paired n u e) : stepMarks n s (h ▸ e) = none := by
  subst u
  exact paired_none n s e q

/-- If every atomic read has its write in the run, no event carries a failure mark. -/
theorem quiet_marks {T : RunTrace} {t : Nat → Nat} (q : Quiet (mt T.toIface t)) :
    marks T = fun _ => none := by
  funext e
  cases e with
  | init => rfl
  | step i e =>
    apply cast_none i.val _ _ (toIface_step_get T i) e
    intro r a
    obtain ⟨w,hw⟩ := q (.step i e) r a
    cases w with
    | init => exact False.elim hw
    | step j w =>
      change liftCycleRel T.toIface (fun tr => tr.base.amo) (.step i e) (.step j w) at hw
      by_cases h : i = j
      · subst j
        exact ⟨w,by simpa [liftCycleRel] using hw⟩
      · simp [liftCycleRel,h] at hw

/-- On quiet runs the computed MT premise coincides with the logged premise. -/
theorem computed_quiet_iff (C : ChipMemConfig) (runs : Computed.Runs)
    (q : ∀ T t, runs T t → Quiet (mt T.toIface t)) :
    Computed.MT C runs ↔ ∀ T t, runs T t → Old C.variant (mt T.toIface t) :=
  ⟨fun h T t r => (quiet_iff (q T t r)).mp (h T t r), fun h T t r => old_allowed (h T t r)⟩

end IsaWitness.Release.WriteBack
