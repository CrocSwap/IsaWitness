/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Cat.AArch64
public import IsaWitness.Std.MemModel.RelLemmas
@[expose] public section
namespace IsaWitness.Std.MemModel.Marks
open Cat
set_option autoImplicit false
variable {E : Type}

/-- Copy only the four ordering flags, preserving every other field and relation. -/
def remark (x y : CandidateExec E) : CandidateExec E :=
  { x with ev := fun i =>
    { x.ev i with
      isAcquire := (y.ev i).isAcquire,
      isAcquirePC := (y.ev i).isAcquirePC, isRelease := (y.ev i).isRelease,
      isNoRet := (y.ev i).isNoRet } }

structure Weaker (x y : CandidateExec E) : Prop where
  same : y = remark x y
  acq : ∀ i, y.A i → x.A i
  pc : ∀ i, y.Q i → x.A i ∨ x.Q i
  rel : ∀ i, y.L i → x.L i
  nr : ∀ i, x.NoRet i → y.NoRet i

private theorem keep {r : Rel E} : Included r r := fun _ _ h => h

private theorem plus {r s : Rel E} (h : Included r s) : Included (rPlus r) (rPlus s) :=
  fun _ _ => TransGen.mono h

private theorem test {p q : ESet E} (h : ∀ i, p i → q i) :
    Included (rIdOn p) (rIdOn q) := fun i _ h' => ⟨h'.1,h i h'.2⟩

private theorem ran {r s : Rel E} (h : Included r s) :
    Included (rIdOn (rRan r)) (rIdOn (rRan s)) :=
  test fun i ⟨j,e⟩ => ⟨j,h j i e⟩

private def ra (x : CandidateExec E) := sInter (sInter x.Exp x.R) x.A
private def rq (x : CandidateExec E) := sInter (sInter x.Exp x.R) x.Q
private def wl (x : CandidateExec E) := sInter (sInter x.Exp x.W) x.L

variable {x y : CandidateExec E}

private theorem readA (h : Weaker x y) :
    Included (rIdOn (ra (remark x y))) (rIdOn (ra x)) :=
  test fun i e => ⟨e.1,h.acq i e.2⟩

private theorem readAQ (h : Weaker x y) :
    Included (rIdOn (sUnion (ra (remark x y)) (rq (remark x y)))) (rIdOn (sUnion (ra x) (rq x))) := by
  apply test
  rintro i (⟨e,a⟩ | ⟨e,q⟩)
  · exact .inl ⟨e,h.acq i a⟩
  · exact (h.pc i q).imp (fun a => ⟨e,a⟩) (fun p => ⟨e,p⟩)

private theorem writeL (h : Weaker x y) :
    Included (rIdOn (wl (remark x y))) (rIdOn (wl x)) :=
  test fun i e => ⟨e.1,h.rel i e.2⟩

private theorem loadBarrier (h : Weaker x y) :
    Included (rIdOn (expRNonNoRet (remark x y))) (rIdOn (expRNonNoRet x)) := by
  apply test
  rintro i (⟨e,n⟩ | ⟨j,k,pre,eq,e,n⟩)
  · exact .inl ⟨e,fun a => n (h.nr i a)⟩
  · exact .inr ⟨j,k,pre,eq,e,fun a => n (h.nr k a)⟩

private theorem dsb (h : Weaker x y) : Included (dsbOb (remark x y)) (dsbOb x) := by
  refine rUnion_mono (rUnion_mono keep ?_) keep
  exact rComp_mono (rComp_mono (rComp_mono (loadBarrier h) keep) keep) keep

private theorem bar (h : Weaker x y) : Included (bob (remark x y)) (bob x) := by
  refine rUnion_mono (rUnion_mono keep (rUnion_mono ?_ keep))
    (rUnion_mono (rUnion_mono ?_ ?_) (rUnion_mono ?_ ?_))
  · exact rComp_mono (rComp_mono (rComp_mono (rComp_mono (loadBarrier h) keep) keep) keep) keep
  · exact rComp_mono (rComp_mono (ran (rComp_mono (rComp_mono (readA h) keep) (writeL h))) keep) keep
  · exact rComp_mono (rComp_mono (writeL h) keep) (readA h)
  · exact rComp_mono (rComp_mono (readAQ h) keep) keep
  · exact rComp_mono keep (writeL h)

private theorem ifb (v : Variant) (h : Weaker x y) :
    Included (ifbOb v (remark x y)) (ifbOb v x) := by
  exact rUnion_mono keep (rUnion_mono (rUnion_mono keep (rComp_mono (dsb h) keep)) keep)

private theorem localOrder (v : Variant) (h : Weaker x y) :
    Included (lob v (remark x y)) (lob v x) := by
  refine plus (rUnion_mono (rUnion_mono keep (rUnion_mono (dsb h) (ifb v h)))
    (rUnion_mono keep (rUnion_mono ?_ (bar h))))
  exact rUnion_mono keep (rComp_mono keep (readAQ h))

/-- Weakening the marks can only remove ordered-before edges. -/
theorem Weaker.ob (v : Variant) (h : Weaker x y) :
    Included (Cat.ob v y) (Cat.ob v x) := by
  rw [h.same]
  have l := localOrder v h
  exact plus (rUnion_mono (rUnion_mono
    (plus (rUnion_mono l (rComp_mono (rComp_mono keep l) keep))) keep) keep)

/-- Every variant preserves consistency when marks weaken, including acquire becoming acquire-PC. -/
theorem Weaker.consistent (v : Variant) (h : Weaker x y) (old : Consistent v x) :
    Consistent v y := by
  refine ⟨irrefl_of_included (h.ob v) old.external, ?_, ?_, ?_⟩
  · rw [h.same]; exact old.coRW
  · rw [h.same]; exact old.coWM
  · rw [h.same]; exact old.atomic
end IsaWitness.Std.MemModel.Marks
