/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Export.InstructionFacts.CatEmbed

open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack

set_option autoImplicit false
@[expose] public section

variable {E : Type}

/-- Fixed before choosing a graph. Each completed failure gives every read byte
the same fresh dynamic access number and decoded Release bit. Other events get none. -/
abbrev Failures (E : Type) := E → Option (Nat × Bool)

def releases (f : Failures E) (r : E) : Bool := (f r).any Prod.snd

/-- One choice covers every byte of a failed access with a uniform decoded bit. -/
def Whole (f : Failures E) (wb : E → Prop) : Prop :=
  ∀ r, wb r → (f r).isSome = true ∧
    ∀ s, (f s).map Prod.fst = (f r).map Prod.fst → wb s ∧ f s = f r

/-- This structural filter alone cannot establish a completed failure. -/
def FailedCas (b : CandidateExec E) (r : E) : Prop :=
  b.R r ∧ (b.ev r).isAtomic = true ∧ ∀ w, ¬ b.amo r w

/-- Events of the extended graph: the events of the log, and one write-back per `r` in `wb`. -/
inductive Ev (wb : E → Prop) : Type where
  | log (e : E)
  | back (r : E) (h : wb r)

variable {wb : E → Prop}

/-- The log event an event belongs to (a write-back belongs to its read). -/
def Ev.root : Ev wb → E
  | .log e => e
  | .back r _ => r

/-- The write-back of a read event: same address, size, thread, instruction and value; a write;
the decoded Release bit, no acquire or no-return mark. -/
def backEvent (r : Event) (release : Bool) : Event :=
  { r with kind := .write, isAcquire := false, isAcquirePC := false, isRelease := release,
           isNoRet := false }

/-- Event metadata of the extended graph. -/
def evW (b : CandidateExec E) (f : Failures E) : Ev wb → Event
  | .log e => b.ev e
  | .back r _ => backEvent (b.ev r) (releases f r)

/-- Selected siblings occupy one contiguous block of distinct byte locations in the log. -/
def Packed (v : Variant) (b : CandidateExec E) (f : Failures E) (wb : E → Prop) : Prop :=
  ∀ r, wb r → ∀ a, b.po r a → f a = f r →
    ¬ b.locRel v r a ∧
    (∀ t, b.po t a → t = r ∨ b.po t r ∨ (b.po r t ∧ f t = f r)) ∧
    (∀ t, b.po r t → b.po a t ∨ (f t = f r ∧ (t = a ∨ b.po t a)))

/-- Place all writes just after the read block, in the same byte order. -/
def poW (b : CandidateExec E) (f : Failures E) : Rel (Ev wb)
  | .log a, .log c => b.po a c
  | .log a, .back r _ => a = r ∨ b.po a r ∨ (b.po r a ∧ f a = f r)
  | .back r _, .log c => b.po r c ∧ f c ≠ f r
  | .back r _, .back s _ => b.po r s

/-- A read-write pairing: as in the log, and each `r` in `wb` with its write-back. -/
def pairW (rel : Rel E) : Rel (Ev wb)
  | .log a, .log c => rel a c
  | .log a, .back r _ => a = r
  | .back _ _, _ => False

/-- A relation of the log that does not mention write-backs. -/
def logOnly (rel : Rel E) : Rel (Ev wb)
  | .log a, .log c => rel a c
  | _, _ => False

/-- Group the newly written bytes of each access and retain the logged groups. -/
def smW (rel : Rel E) (f : Failures E) : Rel (Ev wb)
  | .log a, .log c => rel a c
  | .back r _, .back s _ => (f r).map Prod.fst = (f s).map Prod.fst
  | _, _ => False

/-- A relation read through `root` (step orders: a write-back belongs to its read's step). -/
def onRoot (rel : Rel E) : Rel (Ev wb) := fun a c => rel a.root c.root

/-- A set of log events, as a set of the extended graph. Write-backs are not in it. -/
def OnLog (Q : E → Prop) : Ev wb → Prop := fun a => ∃ e, a = .log e ∧ Q e

/-- `ex` is an execution of skeleton `b` in which exactly the reads in `wb` write back. `rf` and
`co` of `b` are ignored; `b.ev` must carry the observed read values. Only annotated failures
passing the structural filter may be in `wb`.
For RCW and RCWS we follow the instruction pages C6.2.324–339, which permit
writing the value read. The shared pseudocode J1.2.319 keeps `newvalue`,
the proposed value on a failed check. These accounts disagree. This model
covers such failures only under the instruction-page reading. -/
structure Realizes (v : Variant) (b : CandidateExec E) (facts : Failures E) (wb : E → Prop)
    (ex : CandidateExec (Ev wb)) : Prop where
  failed : ∀ r, wb r → FailedCas b r
  whole : Whole facts wb
  packed : Packed v b facts wb
  ev : ex.ev = evW b facts
  po : ex.po = poW b facts
  rmw : ex.rmw = pairW b.rmw
  amo : ex.amo = pairW b.amo
  lxsx : ex.lxsx = logOnly b.lxsx
  sm : ex.sm = smW b.sm facts
  iicoData : ex.iicoData = logOnly b.iicoData
  iicoCtrl : ex.iicoCtrl = logOnly b.iicoCtrl
  iicoOrder : ex.iicoOrder = logOnly b.iicoOrder
  rf_val : ∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val
  rf_total : ∀ r, ex.R r → ∃ w, ex.rf w r
  co_tid : ∀ a c, ex.co a c → (ex.ev c).tid.isSome = true
  wf : ex.WellFormed v

end
end IsaWitness.Release.WriteBack

namespace IsaWitness.Std.MemModel.Cat

set_option autoImplicit false
@[expose] public section

/-- The two internal axioms of `Consistent`. The per-thread trace bridge needs only these. -/
structure Internal {E : Type} (v : Variant) (ex : CandidateExec E) : Prop where
  coRW : coRWAxiom v ex
  coWM : coWMAxiom v ex

end
end IsaWitness.Std.MemModel.Cat
@[expose] public section
/-!
# The write-back premise is weaker than the old one

`noBack ex` is `ex` seen as an extended graph with no write-back. If `ex` is a consistent
execution of skeleton `b`, so is `noBack ex` (`noBack_realizes`, `noBack_consistent`), and an
acyclicity premise carries over (`noBack_acyclic`). So every hardware that satisfies the old
premise satisfies the new one: the repair adds no promise.
-/

namespace IsaWitness.Release.WriteBack
set_option autoImplicit false
open CatEmbed

variable {E : Type} {facts : Failures E} {v : Variant} {b ex : CandidateExec E}

theorem _root_.IsaWitness.Std.MemModel.Cat.Consistent.internal {E : Type} {v : Variant}
    {ex : CandidateExec E} (hc : Cat.Consistent v ex) : Cat.Internal v ex :=
  ⟨hc.coRW, hc.coWM⟩

/-- The empty choice. -/
def noReads : E → Prop := fun _ => False

/-- `ex` as an extended graph without write-backs. -/
def noBack (ex : CandidateExec E) : CandidateExec (Ev (noReads (E := E))) := pull ex Ev.root

theorem root_inj (a c : Ev (noReads (E := E))) (h : a.root = c.root) : a = c := by
  cases a with
  | log a =>
    cases c with
    | log c => exact congrArg Ev.log h
    | back _ hf => exact False.elim hf
  | back _ hf => exact False.elim hf

theorem rootEmbedding (ex : CandidateExec E) :
    Embedding (Ev.root : Ev (noReads (E := E)) → E) ex where
  inj := root_inj
  cover := fun e => .inl ⟨.log e, rfl⟩

/-- Two relations that agree on log events are equal when nothing writes back. -/
theorem rel_ext {r s : Rel (Ev (noReads (E := E)))}
    (h : ∀ a c, r (.log a) (.log c) = s (.log a) (.log c)) : r = s := by
  funext a c
  cases a with
  | log a =>
    cases c with
    | log c => exact h a c
    | back _ hf => exact False.elim hf
  | back _ hf => exact False.elim hf

theorem noBack_realizes (hev : ex.ev = b.ev) (hpo : ex.po = b.po) (hrmw : ex.rmw = b.rmw)
    (hamo : ex.amo = b.amo) (hlx : ex.lxsx = b.lxsx) (hsm : ex.sm = b.sm)
    (hd : ex.iicoData = b.iicoData) (hcc : ex.iicoCtrl = b.iicoCtrl)
    (ho : ex.iicoOrder = b.iicoOrder)
    (hval : ∀ w r, ex.rf w r → (ex.ev w).val = (ex.ev r).val)
    (htot : ∀ r, ex.R r → ∃ w, ex.rf w r)
    (htid : ∀ a c, ex.co a c → (ex.ev c).tid.isSome = true) (hwf : ex.WellFormed v) :
    Realizes v b facts noReads (noBack ex) where
  failed := fun _ h => False.elim h
  whole := fun _ h => False.elim h
  packed := fun _ h => False.elim h
  ev := by
    funext a
    cases a with
    | log a => show ex.ev a = b.ev a; rw [hev]
    | back _ hf => exact False.elim hf
  po := rel_ext fun a c => by show ex.po a c = b.po a c; rw [hpo]
  rmw := rel_ext fun a c => by show ex.rmw a c = b.rmw a c; rw [hrmw]
  amo := rel_ext fun a c => by show ex.amo a c = b.amo a c; rw [hamo]
  lxsx := rel_ext fun a c => by show ex.lxsx a c = b.lxsx a c; rw [hlx]
  sm := rel_ext fun a c => by show ex.sm a c = b.sm a c; rw [hsm]
  iicoData := rel_ext fun a c => by show ex.iicoData a c = b.iicoData a c; rw [hd]
  iicoCtrl := rel_ext fun a c => by show ex.iicoCtrl a c = b.iicoCtrl a c; rw [hcc]
  iicoOrder := rel_ext fun a c => by show ex.iicoOrder a c = b.iicoOrder a c; rw [ho]
  rf_val := fun _ _ h => hval _ _ h
  rf_total := fun r hR => by
    obtain ⟨w, hw⟩ := htot r.root hR
    exact ⟨.log w, hw⟩
  co_tid := fun _ _ h => htid _ _ h
  wf :=
    { rf_type := fun _ _ h => hwf.rf_type _ _ h
      rf_func := fun _ _ _ h1 h2 => root_inj _ _ (hwf.rf_func _ _ _ h1 h2)
      co_loc := fun _ _ h => hwf.co_loc _ _ h
      co_irrefl := fun _ h => hwf.co_irrefl _ h
      co_trans := fun _ _ _ h1 h2 => hwf.co_trans _ _ _ h1 h2
      co_total_same_loc := fun _ _ ha hc hl hne =>
        hwf.co_total_same_loc _ _ ha hc hl fun h => hne (root_inj _ _ h)
      rmw_type := fun _ _ h => hwf.rmw_type _ _ h }

theorem noBack_consistent (hwf : ex.WellFormed v) (hc : Cat.Consistent v ex) :
    Cat.Consistent v (noBack ex) :=
  consistent_pull (rootEmbedding ex) hwf hc

/-- Lifting the extra order through the empty choice preserves joint acyclicity. -/
theorem noBack_acyclic {rel : Rel E} (h : Irreflexive (rPlus (rUnion (Cat.ob v ex) rel))) :
    Irreflexive (rPlus (rUnion (Cat.ob v (noBack ex)) (onRoot rel))) := by
  have hrel : Fwd (Ev.root : Ev (noReads (E := E)) → E) (onRoot rel) rel := fun _ _ h => h
  have hF := fwd_plus (fwd_union (ob_fwd (v := v) (rootEmbedding ex)) hrel)
  exact fun a ha => h a.root (hF a a ha)

end IsaWitness.Release.WriteBack

namespace IsaWitness.Release.WriteBack
variable {E : Type} {facts : Failures E} {v : Variant} {b : CandidateExec E}

/-- A realisation on the original log, with fresh communication relations. -/
def Logged (v : Variant) (b x : CandidateExec E) : Prop :=
  x.ev = b.ev ∧ x.po = b.po ∧ x.rmw = b.rmw ∧ x.amo = b.amo ∧ x.lxsx = b.lxsx ∧
  x.sm = b.sm ∧ x.iicoData = b.iicoData ∧ x.iicoCtrl = b.iicoCtrl ∧
  x.iicoOrder = b.iicoOrder ∧
  (∀ w r, x.rf w r → (x.ev w).val = (x.ev r).val) ∧
  (∀ r, x.R r → ∃ w, x.rf w r) ∧
  (∀ a c, x.co a c → (x.ev c).tid.isSome = true) ∧ x.WellFormed v

def Old (v : Variant) (b : CandidateExec E) : Prop :=
  ∃ x, Logged v b x ∧ Cat.Consistent v x

def WithChoice (v : Variant) (b : CandidateExec E) (facts : Failures E) (wb : E → Prop) : Prop :=
  ∃ x, Realizes v b facts wb x ∧ Cat.Consistent v x

def Allowed (v : Variant) (b : CandidateExec E) (facts : Failures E) : Prop := ∃ wb, WithChoice v b facts wb

/-- An old witness gives a witness with the empty choice. -/
theorem old_empty (h : Old v b) : WithChoice v b facts noReads := by
  obtain ⟨x, ⟨a,c,d,e,f,g,i,j,k,l,m,n,wf⟩,hc⟩ := h
  exact ⟨noBack x, noBack_realizes a c d e f g i j k l m n wf, noBack_consistent wf hc⟩

/-- Every previously allowed outcome remains allowed. -/
theorem old_allowed (h : Old v b) : Allowed v b facts := ⟨_, old_empty h⟩

variable {wb : E → Prop} {x : CandidateExec (Ev wb)} {r w : E}

/-- A logged atomic pair rules out a write-back at that read. -/
theorem no_second (h : Realizes v b facts wb x) (hp : b.amo r w) : ¬wb r :=
  fun hw => (h.failed _ hw).2.2 _ hp

/-- The extra write repeats the value of the read and carries exactly the decoded Release bit. -/
theorem repeat_value (h : Realizes v b facts wb x) (hw : wb r) :
    x.W (.back r hw) ∧ (x.ev (.back r hw)).val = (x.ev (.log r)).val ∧
    (x.ev (.back r hw)).isRelease = releases facts r := by
  change (x.ev _).isW = true ∧ _
  rw [h.ev]
  exact ⟨rfl,rfl,rfl⟩

/-- Choosing one byte forces its sibling into the same write group with the same strength. -/
theorem whole_access (h : Realizes v b facts wb x) (hw : wb r)
    (same : (facts w).map Prod.fst = (facts r).map Prod.fst) :
    ∃ hs : wb w, x.sm (.back r hw) (.back w hs) ∧
      (x.ev (.back w hs)).isRelease = (x.ev (.back r hw)).isRelease := by
  obtain ⟨hs,eq⟩ := (h.whole r hw).2 w same
  refine ⟨hs, by rw [h.sm]; exact same.symm, ?_⟩
  rw [(repeat_value h hs).2.2, (repeat_value h hw).2.2]
  unfold releases
  rw [eq]

end IsaWitness.Release.WriteBack
