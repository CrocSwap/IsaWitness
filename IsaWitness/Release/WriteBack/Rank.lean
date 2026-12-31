module
public import IsaWitness.Release.WriteBack.Shape
@[expose] public section
open IsaWitness.Std.MemModel
namespace IsaWitness.Release.WriteBack.Ranking
open Cat
variable {E : Type} {x : CandidateExec E} {v : Variant} {n : E → Nat}

def Up (n : E → Nat) (r : Rel E) := ∀ a b, r a b → n a < n b

theorem plusUp {r : Rel E} (h : Up n r) : Up n (rPlus r) := by
  intro a b hab
  induction hab with
  | single h' => exact h _ _ h'
  | tail _ h' ih => exact Nat.lt_trans ih (h _ _ h')

theorem nilPlus : rPlus (rEmpty : Rel E) = rEmpty := by
  funext a b
  apply propext
  refine ⟨?_, False.elim⟩
  intro h
  cases h with
  | single u => exact u
  | tail _ u => exact u

theorem nilComp (r : Rel E) : rComp rEmpty r = rEmpty := by
  funext a b; simp [rComp, rEmpty]
theorem compNil (r : Rel E) : rComp r rEmpty = rEmpty := by
  funext a b; simp [rComp, rEmpty]
theorem nilInter (r : Rel E) : rInter rEmpty r = rEmpty := by
  funext a b; simp [rInter, rEmpty]
theorem nilUnion (r : Rel E) : rUnion rEmpty r = r := by
  funext a b; simp [rUnion, rEmpty]
theorem unionNil (r : Rel E) : rUnion r rEmpty = r := by
  funext a b; simp [rUnion, rEmpty]
theorem nilId : rIdOn (sEmpty : ESet E) = rEmpty := by
  funext a b; simp [rIdOn, sEmpty, rEmpty]

/-- Observations of one write also reach its single-copy siblings. -/
def GroupUp (x : CandidateExec E) (n : E → Nat) (a b : E) :=
  ∀ c, b = c ∨ x.sm b c → n a < n c

/-- Sufficient finite checks for an explicit graph of ordinary reads and writes. -/
structure Rank (v : Variant) (x : CandidateExec E) (n : E → Nat) : Prop where
  mem : ∀ a, x.M a
  plain : ∀ a, ¬x.Tag a
  sm : ∀ a b, x.sm a b → x.R b → a = b
  data : ∀ a b, ¬x.iicoData a b
  ctrl : ∀ a b, ¬x.iicoCtrl a b
  ord : ∀ a b, ¬x.iicoOrder a b
  localW : ∀ a b, x.po a b → x.W b → x.locRel v a b → GroupUp x n a b
  pair : ∀ a b, x.rmw a b → n a < n b
  acq : ∀ a b, x.po a b → x.A a ∨ x.Q a → n a < n b
  rel : ∀ a b, x.po a b → x.L b ∨ x.L a → n a < n b
  last : ∀ a b c, x.rmw a b → x.po b c → x.A c ∨ x.Q c → x.locRel v b c →
    (∀ d, x.W d → x.po b d → x.po d c → x.locRel v b d → x.locRel v d c → False) →
    n a < n c
  rf : ∀ a b, x.rf a b → x.extRel a b → GroupUp x n a b
  co : ∀ a b, x.co a b → x.extRel a b → GroupUp x n a b
  fr : ∀ w a b, x.rf w a → x.co w b → x.extRel a b → GroupUp x n a b
  haz : ∀ w b c a, x.rf w b → x.co w c → x.extRel b c → x.po a b → x.R a →
    x.locRel v a b → GroupUp x n a c
  rw : ∀ a b, x.rf b a → ¬x.po a b
  ww : ∀ a b, x.co b a → ¬x.po a b
  wr : ∀ a b w, x.rf w b → x.co w a → ¬x.po a b
  atom : ∀ a b w c, x.rmw a b → x.rf w a → x.co w c → ¬x.co c b

theorem emptyRel {r : Rel E} (h : ∀ a b, ¬r a b) : r = rEmpty :=
  funext fun a => funext fun b => propext ⟨h a b, False.elim⟩

theorem emptySet {s : ESet E} (h : ∀ a, x.M a) (hs : ∀ a, s a → ¬ x.M a) :
    s = sEmpty := funext fun a => propext ⟨fun p => hs a p (h a), False.elim⟩

theorem loc {a b : E} (h : sameLoc v x a b) : x.locRel v a b := by
  rcases h with ⟨_,⟨_,⟨rfl,_⟩,l⟩,rfl,_⟩ | ⟨_,⟨_,⟨rfl,_⟩,l⟩,rfl,_⟩ <;> exact l

theorem same (h : Rank v x n) {a b : E} (l : x.locRel v a b) : sameLoc v x a b :=
  .inl ⟨b, ⟨a, ⟨rfl, .inl (.inl (h.mem a)), fun t => h.plain a t.1⟩, l⟩,
    rfl, .inl (.inl (h.mem b)), fun t => h.plain b t.1⟩

theorem reduce (h : Rank v x n) :
    lobStep v x = rUnion (rUnion (lmws v x) (rComp (lmws v x) x.scaClass)) (rUnion (aob v x) (bob x)) ∧
    pickLob v x = rEmpty := by
  have hd := emptyRel h.data
  have hc := emptyRel h.ctrl
  have ho := emptyRel h.ord
  have hDcCvau : x.DcCvau = sEmpty := by
    apply emptySet h.mem
    intro a p m
    simp only [CandidateExec.DcCvau, CandidateExec.M, CandidateExec.setOf] at p m
    cases e : (x.ev a).kind <;> simp [Event.isDcCvau, Event.isM, Event.isR, Event.isW, e] at p m
  have hDSBFull : x.DSBFull = sEmpty := by
    apply emptySet h.mem
    intro a p m
    simp only [CandidateExec.DSBFull, CandidateExec.M, CandidateExec.setOf] at p m
    cases e : (x.ev a).kind <;> simp [Event.isDsbFull, Event.isM, Event.isR, Event.isW, e] at p m
  have hDSBLd : x.DSBLd = sEmpty := by
    apply emptySet h.mem
    intro a p m
    simp only [CandidateExec.DSBLd, CandidateExec.M, CandidateExec.setOf] at p m
    cases e : (x.ev a).kind <;> simp [Event.isDsbLd, Event.isM, Event.isR, Event.isW, e] at p m
  have hDSBSt : x.DSBSt = sEmpty := by
    apply emptySet h.mem
    intro a p m
    simp only [CandidateExec.DSBSt, CandidateExec.M, CandidateExec.setOf] at p m
    cases e : (x.ev a).kind <;> simp [Event.isDsbSt, Event.isM, Event.isR, Event.isW, e] at p m
  have hRreg : x.Rreg = sEmpty := by
    apply emptySet h.mem
    intro a p m
    simp only [CandidateExec.Rreg, CandidateExec.M, CandidateExec.setOf] at p m
    cases e : (x.ev a).kind <;> simp [Event.isRreg, Event.isM, Event.isR, Event.isW, e] at p m
  have hISB : x.ISB = sEmpty := by
    apply emptySet h.mem
    intro a p m
    simp only [CandidateExec.ISB, CandidateExec.M, CandidateExec.setOf] at p m
    cases e : (x.ev a).kind <;> simp [Event.isIsb, Event.isM, Event.isR, Event.isW, e] at p m
  have hExcEntry : x.ExcEntry = sEmpty := by
    apply emptySet h.mem
    intro a p m
    simp only [CandidateExec.ExcEntry, CandidateExec.M, CandidateExec.setOf] at p m
    cases e : (x.ev a).kind <;> simp [Event.isExcEntry, Event.isM, Event.isR, Event.isW, e] at p m
  have hExcRet : x.ExcRet = sEmpty := by
    apply emptySet h.mem
    intro a p m
    simp only [CandidateExec.ExcRet, CandidateExec.M, CandidateExec.setOf] at p m
    cases e : (x.ev a).kind <;> simp [Event.isExcRet, Event.isM, Event.isR, Event.isW, e] at p m
  have hf : ifbSet v x = sEmpty := by
    funext a
    simp [ifbSet, hISB, hExcEntry, hExcRet, sUnion, sEmpty]
    split <;> simp [sDiff, sEmpty]
  have hu : ∀ a b, lmrs v x a b → x.W a := by
    rintro a b ⟨_, ⟨_, ⟨_, hw⟩, _⟩, _⟩; exact hw
  have hp : pickBasicDep v x = rEmpty := by
    apply emptyRel
    simp only [pickBasicDep, pickDtrm, dtrm, dtrmStep, lrrs, hRreg, nilId,
      iicoDataPlus, iicoCtrlPlus, hd, hc, nilPlus, compNil, unionNil, nilUnion]
    rintro a b ⟨c, ⟨rfl, _, ha⟩, p⟩
    have liftW : ∀ r : Rel E, (∀ i j, r i j → x.W i) → ∀ i j, rPlus r i j → x.W i := by
      intro r hr i j hij
      induction hij with
      | single u => exact hr _ _ u
      | tail _ _ ih => exact ih
    exact not_r_and_w ha (liftW _ (liftW _ hu) _ _ p)
  have diff (y : Rel E) : rDiff rEmpty y = rEmpty := by
    funext a b; simp [rDiff, rEmpty]
  simp only [lobStep, intrOb, tcIb, tcBefore, poSclOb, dsbOb, ifbOb, dob, pob,
    pickLob, pickDep, hp, orderedAddrDep, addrDep, dataDep, ctrlDep, pickAddrDep, pickDataDep, pickCtrlDep,
    iicoDataPlus, iicoOrderPlus, hd, ho, hDcCvau, hDSBFull, hDSBLd,
    hDSBSt, hf, hRreg, nilId, nilPlus, compNil, nilComp, nilInter, unionNil, nilUnion, diff,
    and_self]

theorem barUp (h : Rank v x n) : Up n (bob x) := by
  intro a b hb
  rcases hb with ((d | d | d | d) | d | d) | (d | d) | d | d
  all_goals try solve |
        rcases d with ⟨_, ⟨_, ⟨m, _, ⟨_, hm⟩⟩, _⟩, _⟩
        have u := h.mem m
        simp only [CandidateExec.DMBFull, CandidateExec.DMBLd, CandidateExec.DMBSt,
          CandidateExec.M, CandidateExec.setOf] at hm u
        cases e : (x.ev m).kind <;> simp [Event.isDmbFull, Event.isDmbLd, Event.isDmbSt,
          Event.isM, Event.isR, Event.isW, e] at hm u
  · rcases d with ⟨_, ⟨_, ⟨rfl, _, _, _, eq, _, hl⟩, p⟩, rfl, _⟩
    exact h.rel _ _ p (.inr (eq ▸ hl))
  · rcases d with ⟨_, ⟨_, ⟨rfl, _, hl⟩, p⟩, rfl, _⟩
    exact h.rel _ _ p (.inr hl)
  · rcases d with ⟨_, ⟨_, ⟨rfl, ha⟩, p⟩, rfl, _⟩
    exact h.acq _ _ p (ha.imp And.right And.right)
  · rcases d with ⟨_, ⟨_, ⟨rfl, _⟩, p⟩, rfl, _, hl⟩
    exact h.rel _ _ p (.inl hl)

theorem grouped {a b c : E} (u : GroupUp x n a b) (p : rOpt x.scaClass b c) : n a < n c := by
  rcases p with ⟨_,⟨_,⟨rfl,_⟩,s⟩,rfl,_⟩ | e
  · exact u _ (.inr s)
  · exact u _ (.inl e)

theorem stepUp (h : Rank v x n) : Up n (lobStep v x) := by
  rw [(reduce h).1]
  intro a b hab
  have localUp : ∀ i j, lmws v x i j → GroupUp x n i j := by
    rintro i j ⟨_, ⟨_, ⟨rfl,_⟩,p,l⟩,rfl,_,w⟩
    exact h.localW _ _ p w (loc l)
  rcases hab with (m | ⟨_,m,s⟩) | (t | t) | t
  · exact localUp _ _ m _ (.inl rfl)
  · exact grouped (localUp _ _ m) (.inl s)
  · obtain ⟨_, ⟨_, ⟨rfl,_⟩, m⟩, rfl,_⟩ := t
    exact h.pair _ _ m
  · obtain ⟨_, ⟨c, ⟨_, ⟨rfl,_⟩, m⟩, l⟩, rfl, ac⟩ := t
    obtain ⟨_, ⟨_, ⟨rfl,_⟩, ⟨p,s⟩, ni⟩, rfl,_⟩ := l
    apply h.last _ _ _ m p (ac.imp And.right And.right) (loc s)
    intro d wd p1 p2 s1 s2
    exact ni ⟨d, ⟨d, ⟨p1,same h s1⟩,rfl,wd⟩,p2,same h s2⟩
  · exact barUp h _ _ t

theorem scaEq (h : Rank v x n) {a b : E} (p : rOpt x.scaClass a b) (rb : x.R b) : a = b := by
  rcases p with ⟨_,⟨_,⟨rfl,_⟩,s⟩,rfl,_⟩ | e
  · exact h.sm _ _ s rb
  · exact e

theorem caUp (h : Rank v x n) {a b : E} (p : x.ca a b) (e : x.extRel a b) : GroupUp x n a b := by
  rcases p with ⟨_,r,c⟩ | c
  · exact h.fr _ _ _ r c e
  · exact h.co _ _ c e

/-- The rank certificate orders even exempt stores, so it covers every final
store retained by the draft hazard rule, including single-copy siblings. -/
theorem haz_store (h : Rank v x n) {w b c a d : E}
    (r : x.rf w b) (co : x.co w c) (ext : x.extRel b c) (po : x.po a b)
    (ra : x.R a) (l : x.locRel v a b) (sc : rOpt x.scaClass c d)
    (_store : sDiff (sInter x.Exp x.W) (x.setOf Event.dropsWriteHazard) d) :
    n a < n d :=
  grouped (h.haz _ _ _ _ r co ext po ra l) sc

/-- These checks exclude external cycles with the final-store exception. -/
theorem external (h : Rank v x n) (wf : x.WellFormed v) : externalAxiom v x := by
  suffices u : Up n (rUnion (hwReqs v x) (obs x)) from
    fun a p => Nat.lt_irrefl _ (plusUp u a a p)
  intro a b hab
  rcases hab with (t | t) | ⟨_,t,s⟩ | ⟨_,t,s⟩
  · unfold localHwReqs at t
    rw [(reduce h).2, unionNil] at t
    exact plusUp (plusUp (stepUp h)) _ _ t
  · obtain ⟨_, ⟨_, ⟨_, ⟨_, p, ⟨ca,e⟩⟩,rfl,_⟩,sc⟩,rfl,store⟩ := t
    obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨rfl,⟨_,ra⟩,_⟩,po,l⟩,rfl,_⟩,s⟩,rfl,_,rb⟩ := p
    cases scaEq h s rb
    rcases ca with ⟨_,r,c⟩ | c
    · exact haz_store h r c e po ra (loc l) sc store
    · exact (not_r_and_w rb (wf.co_loc _ _ c).1).elim
  all_goals
    rcases t with ⟨_,⟨_,⟨rfl,_⟩,rf,e⟩,rfl,_⟩ | ⟨_,⟨_,⟨rfl,_⟩,ca,e⟩,rfl,_⟩
    · exact grouped (h.rf _ _ rf e) s
    · exact grouped (caUp h ca e) s

/-- A strictly increasing rank and the local checks certify the full four axioms. -/
theorem certify (h : Rank v x n) (wf : x.WellFormed v) : Consistent v x where
  external := external h wf
  coRW := by
    rintro a ⟨b,p,r⟩
    apply h.rw _ _ r
    rcases p with (⟨_,⟨_,⟨rfl,_⟩,p,_⟩,rfl,_⟩ | ⟨_,⟨_,⟨rfl,_⟩,m⟩,rfl,_⟩) |
      ⟨_,⟨_,⟨rfl,_⟩,p,_⟩,rfl,_⟩
    · exact p
    · exact (wf.rmw_type _ _ m).2.2.1
    · exact p
  coWM := by
    rintro a ⟨b,p,c⟩
    have np : ¬x.po a b := by
      rcases c with ⟨_,r,c⟩ | c
      · exact h.wr _ _ _ r c
      · exact h.ww _ _ c
    rcases p with (p | p) | p <;> rcases p with ⟨_,⟨_,⟨rfl,_⟩,p,_⟩,rfl,_⟩ <;> exact np p
  atomic := by
    rintro a b ⟨⟨m, _, ⟨_,r,c⟩,d⟩,_⟩
    exact h.atom _ _ _ _ m r c d

end IsaWitness.Release.WriteBack.Ranking
