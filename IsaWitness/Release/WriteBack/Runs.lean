module
public import IsaWitness.Release.WriteBack.Quiet
public import IsaWitness.Release.WriteBack.Order
public import IsaWitness.Std.MemModel.Interface.RunMTX
public import IsaWitness.Std.MemModel.Interface.RunMTBar
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack
open Conformance

def mt (R : HwRunTrace) (t : Nat → Nat) : CandidateExec (RunEv R) :=
  ⟨runBaseEvMT R t, runPoMT R t, rEmpty, rEmpty,
   liftCycleRel R (fun tr => tr.base.rmw), liftCycleRel R (fun tr => tr.base.amo),
   liftCycleRel R (fun tr => tr.base.lxsx), liftCycleRel R (fun tr => tr.base.sm),
   liftCycleRel R (fun tr => tr.base.iicoData), liftCycleRel R (fun tr => tr.base.iicoCtrl),
   liftCycleRel R (fun tr => tr.base.iicoOrder)⟩

def exclusive (R : HwRunTrace) (t : Nat → Nat) : CandidateExec (RunEv R) :=
  { mt R t with rmw := rUnion (mt R t).rmw (runLxsxMT R t),
                lxsx := rUnion (mt R t).lxsx (runLxsxMT R t) }

def single (R : HwRunTrace) : CandidateExec (RunEv R) :=
  { mt R (fun _ => 0) with ev := runBaseEv R, po := runPo R }

def bar (R : HwRunTrace) (t : Nat → Nat) (bs : Nat → List BarrierKind) :
    CandidateExec (RunEvB R bs) :=
  ⟨runBaseEvB R t bs, runPoMTB R t bs, rEmpty, rEmpty,
   liftCycleRelB R bs (fun tr => tr.base.rmw), liftCycleRelB R bs (fun tr => tr.base.amo),
   liftCycleRelB R bs (fun tr => tr.base.lxsx), liftCycleRelB R bs (fun tr => tr.base.sm),
   liftCycleRelB R bs (fun tr => tr.base.iicoData), liftCycleRelB R bs (fun tr => tr.base.iicoCtrl),
   liftCycleRelB R bs (fun tr => tr.base.iicoOrder)⟩

variable {R : HwRunTrace} {t : Nat → Nat} {bs : Nat → List BarrierKind}
  {v : Variant} {x : CandidateExec (RunEv R)}

/-- The old run interfaces are exactly the logged skeletons. -/
theorem interfaces :
    (RealizesRunMT v R t x ↔ Logged v (mt R t) x) ∧
    (RealizesRunMTX v R t x ↔ Logged v (exclusive R t) x) ∧
    (RealizesRunV2 v R x ↔ Logged v (single R) x) ∧
    (∀ z, RealizesRunMTBar v R t bs z ↔ BarsOnCycles R bs ∧ Logged v (bar R t bs) z) :=
  ⟨Iff.rfl,Iff.rfl,Iff.rfl,fun _ => Iff.rfl⟩

/-- Index the run predicate by evidence from the producer, even for identical erased logs. -/
abbrev AnnotatedMT := (r : HwRunTraceMT) → Failures (RunEv r.run) → Prop
abbrev Annotated := (r : HwRunTrace) → Failures (RunEv r) → Prop

def eraseMT (runs : AnnotatedMT) (r : HwRunTraceMT) := ∃ f, runs r f

def MT (C : ChipMemConfig) (runs : AnnotatedMT) :=
  ∀ r f, runs r f → Allowed C.variant (mt r.run r.thr) f

def MTA (C : ChipMemConfig) (runs : AnnotatedMT) :=
  ∀ r f, runs r f → Ordered C.variant (mt r.run r.thr) f (atomicBoundaryOrderMT r.run)

def MTB (C : ChipMemConfig) (runs : AnnotatedMT) :=
  ∀ r f, runs r f → Ordered C.variant (mt r.run r.thr) f (boundaryOrderMT r.run r.thr)

def MTX (C : ChipMemConfig) (runs : AnnotatedMT) :=
  ∀ r f, runs r f → Allowed C.variant (exclusive r.run r.thr) f

def barFacts {R : HwRunTrace} {bs : Nat → List BarrierKind}
    (f : Failures (RunEv R)) : Failures (RunEvB R bs)
  | .mem e => f e
  | .bar _ _ => none

def BarRun (v : Variant) (R : HwRunTrace) (t : Nat → Nat) (bs : Nat → List BarrierKind)
    (f : Failures (RunEv R)) :=
  BarsOnCycles R bs ∧ Ordered v (bar R t bs) (barFacts f) (atomicBoundaryOrderMTB R bs)

def V2B (C : ChipMemConfig) (runs : Annotated) :=
  ∀ r f, runs r f → Ordered C.variant (single r) f (boundaryOrder r)

variable {C : ChipMemConfig} {runs : AnnotatedMT}

/-- Plain conformance implies plain conformance with optional write-backs. -/
theorem mt_of_old (h : LoggedConformsRunMT C (eraseMT runs)) : MT C runs :=
  fun r f p => old_allowed (h r ⟨f,p⟩)

/-- The same implication holds with atomic-step boundaries. -/
theorem mta_of_old (h : LoggedConformsRunMTA C (eraseMT runs)) : MTA C runs :=
  fun r f p => ordered_of_old (h r ⟨f,p⟩)

/-- The same implication holds with all agent boundaries. -/
theorem mtb_of_old (h : LoggedConformsRunMTB C (eraseMT runs)) : MTB C runs :=
  fun r f p => ordered_of_old (h r ⟨f,p⟩)

/-- Exclusive pairs do not change the empty-choice argument. -/
theorem mtx_of_old (h : ∀ r, eraseMT runs r → ∃ z,
    RealizesRunMTX C.variant r.run r.thr z ∧ Cat.Consistent C.variant z) : MTX C runs :=
  fun r f p => old_allowed (h r ⟨f,p⟩)

/-- Barrier placement and the boundary assumption are preserved. -/
theorem bar_of_old {z} {f : Failures (RunEv R)} (h : RealizesRunMTBar v R t bs z)
    (c : Cat.Consistent v z) (a : BlocksAtAtomicMTB v R bs z) : BarRun v R t bs f :=
  ⟨h.1,ordered_of_old ⟨z,h.2,c,a⟩⟩

/-- The single-user boundary premise also transfers. -/
theorem v2b_of_old {rs : Annotated} (h : LoggedConformsRunV2B C (fun r => ∃ f, rs r f)) : V2B C rs :=
  fun r f p => ordered_of_old (h r ⟨f,p⟩)

/-- The user condition inspects every consistent graph meeting the same boundary premise. -/
def UserCondition (v : Variant) (R : HwRunTrace) (t : Nat → Nat) (f : Failures (RunEv R)) :=
  ∀ wb z, Realizes v (mt R t) f wb z → Cat.Consistent v z →
    Irreflexive (rPlus (rUnion (Cat.ob v z) (onRoot (atomicBoundaryOrderMT R)))) →
    RaceFreeW v z (OnLog RunEv.IsUser) ∧
    StepForward R (fun a b => hbW v z (.log a) (.log b))

end IsaWitness.Release.WriteBack
