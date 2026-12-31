/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.WriteBack.Quiet
public import IsaWitness.Std.MemModel.Export.InstructionFacts.Marks
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
set_option autoImplicit false
variable {E : Type} {v : Variant} {b : CandidateExec E} {f : Failures E}

/-- Drop Release on any set of accesses and mark extra accesses in previously empty slots. -/
def relax (f extra : Failures E) (drop : Nat → Bool) : Failures E := fun i =>
  match f i with
  | none => extra i
  | some (k,l) => some (k,l && !drop k)

/-- Access numbers on added marks must be fresh, as they denote different dynamic accesses. -/
def Fresh (f extra : Failures E) : Prop :=
  ∀ i k l, f i = some (k,l) → ∀ j, f j = none → (extra j).map Prod.fst ≠ some k

/-- Keep the chosen bytes, all edges and all metadata except optional Release marks. -/
theorem relax_graph {extra : Failures E} (fresh : Fresh f extra) (drop : Nat → Bool)
    {wb : E → Prop} {x : CandidateExec (Ev wb)} (hr : Realizes v b f wb x) :
    let g := relax f extra drop
    let y := {x with ev := evW b g}
    Realizes v b g wb y ∧ Marks.Weaker x y := by
  let g := relax f extra drop
  have marked (r) (hw : wb r) : ∃ k l, f r = some (k,l) := by
    have := (hr.whole r hw).1
    cases e : f r with
    | none => simp [e] at this
    | some p => exact ⟨p.1,p.2,rfl⟩
  have ids (r) (hw : wb r) (s) :
      (g s).map Prod.fst = (g r).map Prod.fst ↔ (f s).map Prod.fst = (f r).map Prod.fst := by
    obtain ⟨k,l,e⟩ := marked r hw
    cases u : f s with
    | none => simp [g, relax, e, u, fresh r k l e s u]
    | some p => simp [g, relax, e, u]
  have eq (r) (hw : wb r) (s) : g s = g r ↔ f s = f r := by
    constructor
    · intro e
      exact ((hr.whole r hw).2 s ((ids r hw s).mp (congrArg _ e))).2
    · intro u
      obtain ⟨k,l,e⟩ := marked r hw
      simp [g, relax, u, e]
  let y := {x with ev := evW b g}
  have weak : Marks.Weaker x y := by
    have ey : y = Marks.remark x y := by
      unfold Marks.remark
      suffices evW b g = (fun i => {x.ev i with
          isAcquire := (y.ev i).isAcquire,
          isAcquirePC := (y.ev i).isAcquirePC, isRelease := (y.ev i).isRelease,
          isNoRet := (y.ev i).isNoRet}) by
        exact congrArg (fun ev => {x with ev := ev}) this
      rw [hr.ev]
      funext i
      cases i <;> rfl
    refine ⟨ey, ?_, ?_, ?_, ?_⟩
    · intro i
      unfold CandidateExec.A
      unfold CandidateExec.setOf
      rw [hr.ev]
      cases i <;> exact id
    · intro i h
      right
      unfold CandidateExec.Q
      unfold CandidateExec.setOf
      rw [hr.ev]
      cases i <;> exact h
    · intro i
      unfold CandidateExec.L
      unfold CandidateExec.setOf
      rw [hr.ev]
      cases i with
      | log => exact id
      | back r hw =>
        obtain ⟨k,l,e⟩ := marked r hw
        change releases g r = true → releases f r = true
        simp [releases,g,relax,e]
        exact fun h _ => h
    · intro i
      unfold CandidateExec.NoRet
      unfold CandidateExec.setOf
      rw [hr.ev]
      cases i <;> exact id
  change Realizes v b g wb y ∧ Marks.Weaker x y
  refine ⟨?_,weak⟩
  refine ⟨hr.failed, ?_, ?_, rfl, ?_, hr.rmw, hr.amo, hr.lxsx, ?_,
    hr.iicoData, hr.iicoCtrl, hr.iicoOrder, ?_, ?_, ?_, ?_⟩
  · intro r hw
    obtain ⟨k,l,e⟩ := marked r hw
    refine ⟨by simp [g,relax,e], fun s hs => ?_⟩
    have u := (hr.whole r hw).2 s ((ids r hw s).mp hs)
    exact ⟨u.1,(eq r hw s).mpr u.2⟩
  · intro r hw a hp he
    obtain ⟨u,d,c⟩ := hr.packed r hw a hp ((eq r hw a).mp he)
    change _ ∧ (∀ t, _ → _ ∨ _ ∨ (_ ∧ g t = g r)) ∧ ∀ t, _ → _ ∨ (g t = g r ∧ _)
    simp only [eq r hw]
    exact ⟨u,d,c⟩
  · change x.po = poW b g
    rw [hr.po]
    funext a c
    cases a <;> cases c <;> try rfl
    · exact propext (or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl (eq _ (by assumption) _).symm)))
    · exact propext (and_congr Iff.rfl (not_congr (eq _ (by assumption) _).symm))
  · change x.sm = smW b.sm g
    rw [hr.sm]
    funext a c
    cases a <;> cases c <;> try rfl
    exact propext (ids _ (by assumption) _).symm
  · rw [weak.same]; exact hr.rf_val
  · rw [weak.same]; exact hr.rf_total
  · rw [weak.same]; exact hr.co_tid
  · rw [weak.same]
    exact ⟨hr.wf.rf_type, hr.wf.rf_func, hr.wf.co_loc, hr.wf.co_irrefl,
      hr.wf.co_trans, hr.wf.co_total_same_loc, hr.wf.rmw_type⟩

/-- Adding fresh marks and clearing Release per access preserve every previously allowed choice. -/
theorem relax_choice {extra : Failures E} (fresh : Fresh f extra) (drop : Nat → Bool)
    {wb : E → Prop} (h : WithChoice v b f wb) : WithChoice v b (relax f extra drop) wb := by
  obtain ⟨x,hr,hc⟩ := h
  obtain ⟨r,w⟩ := relax_graph fresh drop hr
  exact ⟨_,r,w.consistent v hc⟩

/-- Weakening marks preserves joint acyclicity with any fixed relation on the log. -/
theorem relax_ordered {extra : Failures E} {rel : Rel E} (fresh : Fresh f extra)
    (drop : Nat → Bool) (h : Ordered v b f rel) : Ordered v b (relax f extra drop) rel := by
  obtain ⟨wb,x,hr,hc,ac⟩ := h
  obtain ⟨r,w⟩ := relax_graph fresh drop hr
  refine ⟨wb,_,r,w.consistent v hc,fun i p => ac i ?_⟩
  exact TransGen.mono (rUnion_mono (w.ob v) (fun _ _ u => u)) p

/-- Unknown instructions may enable extra writes and lose Release without excluding an outcome. -/
theorem relax_allowed {extra : Failures E} (fresh : Fresh f extra) (drop : Nat → Bool)
    (h : Allowed v b f) : Allowed v b (relax f extra drop) :=
  let ⟨_,hc⟩ := h
  ⟨_,relax_choice fresh drop hc⟩

end IsaWitness.Release.WriteBack
