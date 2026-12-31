module
public import IsaWitness.Release.WriteBack.Base
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open CatEmbed
variable {E : Type} {facts : Failures E} {v : Variant} {b : CandidateExec E} {w : E → Prop}
  {x : CandidateExec (Ev w)} {rel : Rel E}

/-- Every atomic read has its write in the log. This requires more than
absence of failed CAS. A failed RCW or RCWS check for CLR, SWP or SET also counts. -/
def Quiet (b : CandidateExec E) : Prop := ∀ i, b.R i → (b.ev i).isAtomic = true → ∃ j, b.amo i j

theorem quiet_empty (q : Quiet b) (h : Realizes v b facts w x) : w = noReads := by
  funext i
  apply propext
  refine ⟨fun hi => ?_,False.elim⟩
  obtain ⟨r,a,f⟩ := h.failed i hi
  obtain ⟨j,p⟩ := q _ r a
  exact f j p

theorem logEmbedding (x : CandidateExec (Ev (noReads (E := E)))) : Embedding Ev.log x where
  inj := fun _ _ h => by cases h; rfl
  cover := by
    rintro (a|⟨i,p⟩)
    · exact .inl ⟨a,rfl⟩
    · exact False.elim p

theorem recover {x : CandidateExec (Ev (noReads (E := E)))} (h : Realizes v b facts noReads x) :
    Logged v b (pull x Ev.log) := by
  have f := h.wf
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,fun _ _ u => h.rf_val _ _ u,?_,
    fun _ _ u => h.co_tid _ _ u,?_⟩
  all_goals try solve | simp only [pull,h.ev,h.po,h.rmw,h.amo,h.lxsx,h.sm,h.iicoData,h.iicoCtrl,h.iicoOrder]; rfl
  · intro r hr
    obtain ⟨s,p⟩ := h.rf_total (.log r) hr
    cases s with
    | log s => exact ⟨s,p⟩
    | back _ a => exact False.elim a
  · exact {
      rf_type := fun _ _ p => f.rf_type _ _ p
      rf_func := fun _ _ _ p q => (logEmbedding x).inj _ _ (f.rf_func _ _ _ p q)
      co_loc := fun _ _ p => f.co_loc _ _ p
      co_irrefl := fun _ p => f.co_irrefl _ p
      co_trans := fun _ _ _ p q => f.co_trans _ _ _ p q
      co_total_same_loc := fun _ _ u t l ne =>
        f.co_total_same_loc _ _ u t l (fun e => ne ((logEmbedding x).inj _ _ e))
      rmw_type := fun _ _ p => f.rmw_type _ _ p }

/-- Empty choices give exactly the old executions up to relabelling. -/
theorem empty_iff : WithChoice v b facts noReads ↔ Old v b := by
  refine ⟨?_,old_empty⟩
  rintro ⟨x,h,c⟩
  exact ⟨_,recover h,consistent_pull (logEmbedding x) h.wf c⟩

/-- On quiet runs the old premise and the repair agree. -/
theorem quiet_iff (q : Quiet b) : Allowed v b facts ↔ Old v b := by
  refine ⟨?_,old_allowed⟩
  rintro ⟨w,x,h,c⟩
  have e := quiet_empty q h
  subst w
  exact empty_iff.mp ⟨x,h,c⟩

def Ordered (v : Variant) (b : CandidateExec E) (facts : Failures E) (rel : Rel E) : Prop :=
  ∃ w x, Realizes v b facts w x ∧ Cat.Consistent v x ∧
    Irreflexive (rPlus (rUnion (Cat.ob v x) (onRoot rel)))

def OldOrdered (v : Variant) (b : CandidateExec E) (rel : Rel E) : Prop :=
  ∃ x, Logged v b x ∧ Cat.Consistent v x ∧ Irreflexive (rPlus (rUnion (Cat.ob v x) rel))

/-- The old execution also witnesses the repair with any additional step order. -/
theorem ordered_of_old (h : OldOrdered v b rel) : Ordered v b facts rel := by
  obtain ⟨x,⟨a,c,d,e,f,g,i,j,k,l,m,n,wf⟩,hc,r⟩ := h
  exact ⟨_,_,noBack_realizes a c d e f g i j k l m n wf,noBack_consistent wf hc,noBack_acyclic r⟩

/-- Quiet runs also preserve the boundary-order premise in both directions. -/
theorem quiet_ordered (q : Quiet b) : Ordered v b facts rel ↔ OldOrdered v b rel := by
  refine ⟨?_,ordered_of_old⟩
  rintro ⟨w,x,h,c,r⟩
  have e := quiet_empty q h
  subst w
  refine ⟨_,recover h,consistent_pull (logEmbedding x) h.wf c,?_⟩
  have u : Fwd (Ev.log (wb := noReads)) rel (onRoot rel) := fun _ _ p => p
  have k := fwd_plus (fwd_union (ob_fwd (v := v) (logEmbedding x)) u)
  exact fun i p => r _ (k i i p)

end IsaWitness.Release.WriteBack
