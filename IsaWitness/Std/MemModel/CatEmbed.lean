/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Cat.AArch64
@[expose] public section
/-!
# Cat transfer along an embedding (Lane CO, O-RunBarriers)

`pull ex f` is the candidate execution on `E'` that `f : E' → E` induces: event metadata and every
base relation are read through `f`. If `f` is injective and every event outside its image is a
non-memory, non-register-write event that is not an `lxsx` source (`Embedding f ex`), then:

* `ob_fwd`: `Cat.ob v (pull ex f) a b → Cat.ob v ex (f a) (f b)`;
* `consistent_pull`: `Cat.Consistent v ex → Cat.Consistent v (pull ex f)` (given `ex.WellFormed v`).

Use: dropping barrier events (`RunEvB` to `RunEv`) can only remove `ob` edges. Every `aarch64.cat`
operator is monotone, except the negative occurrences (`intervening`, `~same-instance`,
`~range(lxsx)`, the `atomic` exception, `~(Exp & R)`, set differences). Those need the reverse
direction, which holds because their witnesses are memory or register-write events, all of them in
the image.
-/

namespace IsaWitness.Std.MemModel.CatEmbed
set_option autoImplicit false
open Cat

variable {E E' : Type}

/-- The execution on `E'` induced by `f`. -/
@[expose] def pull (ex : CandidateExec E) (f : E' → E) : CandidateExec E' where
  ev := fun a => ex.ev (f a)
  po := fun a b => ex.po (f a) (f b)
  rf := fun a b => ex.rf (f a) (f b)
  co := fun a b => ex.co (f a) (f b)
  rmw := fun a b => ex.rmw (f a) (f b)
  amo := fun a b => ex.amo (f a) (f b)
  lxsx := fun a b => ex.lxsx (f a) (f b)
  sm := fun a b => ex.sm (f a) (f b)
  iicoData := fun a b => ex.iicoData (f a) (f b)
  iicoCtrl := fun a b => ex.iicoCtrl (f a) (f b)
  iicoOrder := fun a b => ex.iicoOrder (f a) (f b)

/-- `f` is injective and misses only events that are neither memory accesses nor register writes
nor `lxsx` sources (barriers, in the run carrier). -/
structure Embedding (f : E' → E) (ex : CandidateExec E) : Prop where
  inj : ∀ a b, f a = f b → a = b
  cover : ∀ e, (∃ a, f a = e) ∨ (¬ ex.W e ∧ ¬ ex.R e ∧ ¬ ex.Wreg e ∧ ∀ x, ¬ ex.lxsx e x)

section Comb
variable (f : E' → E)

def Fwd (r' : Rel E') (r : Rel E) : Prop := ∀ a b, r' a b → r (f a) (f b)
def Bwd (r' : Rel E') (r : Rel E) : Prop := ∀ a b, r (f a) (f b) → r' a b
def SEq (S' : ESet E') (S : ESet E) : Prop := ∀ a, S' a ↔ S (f a)

variable {f}
variable {r' s' : Rel E'} {r s : Rel E} {S' T' : ESet E'} {S T : ESet E}

theorem fwd_comp (h1 : Fwd f r' r) (h2 : Fwd f s' s) : Fwd f (rComp r' s') (rComp r s) :=
  fun _ _ ⟨c, h, h'⟩ => ⟨f c, h1 _ _ h, h2 _ _ h'⟩
theorem fwd_union (h1 : Fwd f r' r) (h2 : Fwd f s' s) : Fwd f (rUnion r' s') (rUnion r s) :=
  fun _ _ h => h.elim (fun h => .inl (h1 _ _ h)) (fun h => .inr (h2 _ _ h))
theorem fwd_inter (h1 : Fwd f r' r) (h2 : Fwd f s' s) : Fwd f (rInter r' s') (rInter r s) :=
  fun _ _ h => ⟨h1 _ _ h.1, h2 _ _ h.2⟩
theorem fwd_idOn (h : SEq f S' S) : Fwd f (rIdOn S') (rIdOn S) :=
  fun _ _ ⟨e, hs⟩ => ⟨congrArg f e, (h _).1 hs⟩
theorem fwd_id : Fwd f (rId : Rel E') rId := fun _ _ h => congrArg f h
theorem fwd_opt (h : Fwd f r' r) : Fwd f (rOpt r') (rOpt r) := fwd_union h fwd_id
theorem fwd_inv (h : Fwd f r' r) : Fwd f (rInv r') (rInv r) := fun a b hab => h b a hab
theorem fwd_plus (h : Fwd f r' r) : Fwd f (rPlus r') (rPlus r) := by
  intro a b hab
  induction hab with
  | single hs => exact .single (h _ _ hs)
  | tail _ hs ih => exact .tail ih (h _ _ hs)
theorem fwd_diff (h1 : Fwd f r' r) (h2 : Bwd f s' s) : Fwd f (rDiff r' s') (rDiff r s) :=
  fun _ _ h => ⟨h1 _ _ h.1, fun hs => h.2 (h2 _ _ hs)⟩

theorem seq_inter (h1 : SEq f S' S) (h2 : SEq f T' T) : SEq f (sInter S' T') (sInter S T) :=
  fun a => and_congr (h1 a) (h2 a)
theorem seq_union (h1 : SEq f S' S) (h2 : SEq f T' T) : SEq f (sUnion S' T') (sUnion S T) :=
  fun a => or_congr (h1 a) (h2 a)
theorem seq_diff (h1 : SEq f S' S) (h2 : SEq f T' T) : SEq f (sDiff S' T') (sDiff S T) :=
  fun a => and_congr (h1 a) (not_congr (h2 a))
theorem seq_compl (h1 : SEq f S' S) : SEq f (sCompl S') (sCompl S) :=
  fun a => not_congr (h1 a)
theorem seq_ite (c : Prop) [Decidable c] (h1 : SEq f S' S) (h2 : SEq f T' T) :
    SEq f (if c then S' else T') (if c then S else T) := by
  by_cases hc : c
  · simp only [hc, if_true]; exact h1
  · simp only [hc, if_false]; exact h2

theorem bwd_union (h1 : Bwd f r' r) (h2 : Bwd f s' s) : Bwd f (rUnion r' s') (rUnion r s) :=
  fun _ _ h => h.elim (fun h => .inl (h1 _ _ h)) (fun h => .inr (h2 _ _ h))
theorem bwd_inter (h1 : Bwd f r' r) (h2 : Bwd f s' s) : Bwd f (rInter r' s') (rInter r s) :=
  fun _ _ h => ⟨h1 _ _ h.1, h2 _ _ h.2⟩
theorem bwd_idOn_l (h1 : SEq f S' S) (h2 : Bwd f r' r) :
    Bwd f (rComp (rIdOn S') r') (rComp (rIdOn S) r) := by
  rintro a b ⟨c, ⟨rfl, hs⟩, h⟩
  exact ⟨a, ⟨rfl, (h1 a).2 hs⟩, h2 _ _ h⟩
theorem bwd_idOn_r (h1 : Bwd f r' r) (h2 : SEq f S' S) :
    Bwd f (rComp r' (rIdOn S')) (rComp r (rIdOn S)) := by
  rintro a b ⟨c, h, ⟨rfl, hs⟩⟩
  exact ⟨b, h1 _ _ h, ⟨rfl, (h2 b).2 hs⟩⟩
/-- Reverse direction through a middle filter whose members all lie in the image. -/
theorem bwd_mid (h1 : Bwd f r' r) (h2 : SEq f S' S) (h3 : Bwd f s' s)
    (hc : ∀ c, S c → ∃ c', f c' = c) :
    Bwd f (rComp (rComp r' (rIdOn S')) s') (rComp (rComp r (rIdOn S)) s) := by
  rintro a b ⟨c, ⟨d, h, ⟨rfl, hs⟩⟩, h'⟩
  obtain ⟨c', rfl⟩ := hc _ hs
  exact ⟨c', ⟨c', h1 _ _ h, ⟨rfl, (h2 c').2 hs⟩⟩, h3 _ _ h'⟩

end Comb

variable {v : Variant} {ex : CandidateExec E} {f : E' → E}

local notation "I" => fun _ => Iff.rfl
local notation "Bs" => fun _ _ h => h

theorem iicoDataPlus_fwd : Fwd f (iicoDataPlus (pull ex f)) (iicoDataPlus ex) := fwd_plus Bs
theorem iicoCtrlPlus_fwd : Fwd f (iicoCtrlPlus (pull ex f)) (iicoCtrlPlus ex) := fwd_plus Bs
theorem iicoOrderPlus_fwd : Fwd f (iicoOrderPlus (pull ex f)) (iicoOrderPlus ex) := fwd_plus Bs
theorem iiAddr_fwd : Fwd f (iiAddr (pull ex f)) (iiAddr ex) :=
  fwd_comp (fwd_idOn I) iicoDataPlus_fwd
theorem iiData_fwd : Fwd f (iiData (pull ex f)) (iiData ex) :=
  fwd_comp (fwd_idOn I) (fwd_plus (fwd_union iicoDataPlus_fwd iicoCtrlPlus_fwd))
theorem sameLoc_fwd : Fwd f (sameLoc v (pull ex f)) (sameLoc v ex) :=
  fwd_union (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I))
    (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I))
theorem sameLoc_bwd : Bwd f (sameLoc v (pull ex f)) (sameLoc v ex) :=
  bwd_union (bwd_idOn_r (bwd_idOn_l I Bs) I) (bwd_idOn_r (bwd_idOn_l I Bs) I)

theorem image_of_W (hE : Embedding f ex) {c : E} (h : ex.W c) : ∃ c', f c' = c :=
  (hE.cover c).resolve_right fun ho => ho.1 h
theorem image_of_R (hE : Embedding f ex) {c : E} (h : ex.R c) : ∃ c', f c' = c :=
  (hE.cover c).resolve_right fun ho => ho.2.1 h
theorem image_of_Wreg (hE : Embedding f ex) {c : E} (h : ex.Wreg c) : ∃ c', f c' = c :=
  (hE.cover c).resolve_right fun ho => ho.2.2.1 h

theorem lrrs_fwd (hE : Embedding f ex) : Fwd f (lrrs (pull ex f)) (lrrs ex) :=
  fwd_comp (fwd_comp (fwd_idOn I) (fwd_diff (fwd_inter Bs Bs)
    (bwd_mid (bwd_inter Bs Bs) I (bwd_inter Bs Bs) fun _ hc => image_of_Wreg hE hc))) (fwd_idOn I)
theorem lmws_fwd : Fwd f (lmws v (pull ex f)) (lmws v ex) :=
  fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs sameLoc_fwd)) (fwd_idOn I)
theorem lmrs_fwd (hE : Embedding f ex) : Fwd f (lmrs v (pull ex f)) (lmrs v ex) :=
  fwd_comp (fwd_comp (fwd_idOn I) (fwd_diff (fwd_inter Bs sameLoc_fwd)
    (bwd_mid (bwd_inter Bs sameLoc_bwd) I (bwd_inter Bs sameLoc_bwd)
      fun _ hc => image_of_W hE hc))) (fwd_idOn I)

theorem ranLxsx_seq (hE : Embedding f ex) :
    SEq f (sCompl (rRan (pull ex f).lxsx)) (sCompl (rRan ex.lxsx)) := by
  refine seq_compl fun a => ⟨fun ⟨x, h⟩ => ⟨f x, h⟩, fun ⟨y, h⟩ => ?_⟩
  rcases hE.cover y with ⟨y', rfl⟩ | ho
  · exact ⟨y', h⟩
  · exact (ho.2.2.2 _ h).elim

theorem dtrmStep_fwd (hE : Embedding f ex) : Fwd f (dtrmStep v (pull ex f)) (dtrmStep v ex) :=
  fwd_union (fwd_union (fwd_comp (fwd_idOn (ranLxsx_seq hE)) (lrrs_fwd hE)) (lmrs_fwd hE))
    iicoDataPlus_fwd
theorem dtrm_fwd (hE : Embedding f ex) : Fwd f (dtrm v (pull ex f)) (dtrm v ex) :=
  fwd_plus (dtrmStep_fwd hE)
theorem dataDep_fwd (hE : Embedding f ex) : Fwd f (dataDep v (pull ex f)) (dataDep v ex) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter (dtrm_fwd hE) Bs)) (fwd_idOn I))
    (fwd_inter iicoDataPlus_fwd iiData_fwd)) (fwd_idOn I)
theorem addrDep_fwd (hE : Embedding f ex) : Fwd f (addrDep v (pull ex f)) (addrDep v ex) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter (dtrm_fwd hE) Bs)) (fwd_idOn I))
    (fwd_inter iicoDataPlus_fwd iiAddr_fwd)) (fwd_idOn I)
theorem ctrlDep_fwd (hE : Embedding f ex) : Fwd f (ctrlDep v (pull ex f)) (ctrlDep v ex) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter (dtrm_fwd hE) Bs))
    (fwd_idOn I)) iicoDataPlus_fwd) (fwd_idOn I)) Bs
theorem pickDtrm_fwd (hE : Embedding f ex) : Fwd f (pickDtrm v (pull ex f)) (pickDtrm v ex) :=
  fwd_plus (fwd_union (dtrm_fwd hE) iicoCtrlPlus_fwd)
theorem pickBasicDep_fwd (hE : Embedding f ex) :
    Fwd f (pickBasicDep v (pull ex f)) (pickBasicDep v ex) :=
  fwd_comp (fwd_idOn I) (pickDtrm_fwd hE)
theorem pickAddrDep_fwd (hE : Embedding f ex) :
    Fwd f (pickAddrDep v (pull ex f)) (pickAddrDep v ex) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter (pickDtrm_fwd hE) Bs))
    (fwd_idOn I)) (fwd_inter iicoDataPlus_fwd iiAddr_fwd)) (fwd_idOn I)
theorem pickDataDep_fwd (hE : Embedding f ex) :
    Fwd f (pickDataDep v (pull ex f)) (pickDataDep v ex) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter (pickDtrm_fwd hE) Bs))
    (fwd_idOn I)) (fwd_inter (fwd_union iicoDataPlus_fwd
      (fwd_comp iicoDataPlus_fwd iicoCtrlPlus_fwd)) iiData_fwd)) (fwd_idOn I)
theorem pickCtrlDep_fwd (hE : Embedding f ex) :
    Fwd f (pickCtrlDep v (pull ex f)) (pickCtrlDep v ex) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter (pickDtrm_fwd hE) Bs))
    (fwd_idOn I)) iicoDataPlus_fwd) (fwd_idOn I)) Bs
theorem pickDep_fwd (hE : Embedding f ex) : Fwd f (pickDep v (pull ex f)) (pickDep v ex) :=
  fwd_diff (fwd_union (fwd_union (pickBasicDep_fwd hE) (pickAddrDep_fwd hE))
    (fwd_union (pickDataDep_fwd hE) (pickCtrlDep_fwd hE))) Bs


/-! ## `aarch64hwreqs.cat` -/

theorem fwd_bar {S1' S2' S3' : ESet E'} {S1 S2 S3 : ESet E} {p' : Rel E'} {p : Rel E}
    (h1 : SEq f S1' S1) (hp : Fwd f p' p) (h2 : SEq f S2' S2) (h3 : SEq f S3' S3) :
    Fwd f (rComp (rComp (rComp (rComp (rIdOn S1') p') (rIdOn S2')) p') (rIdOn S3'))
      (rComp (rComp (rComp (rComp (rIdOn S1) p) (rIdOn S2)) p) (rIdOn S3)) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn h1) hp) (fwd_idOn h2)) hp) (fwd_idOn h3)

theorem tcBefore_fwd : Fwd f (tcBefore (pull ex f)) (tcBefore ex) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) iicoDataPlus_fwd) (fwd_idOn I))
    iicoCtrlPlus_fwd) (fwd_idOn I)
theorem tcIb_fwd : Fwd f (tcIb (pull ex f)) (tcIb ex) := fwd_comp tcBefore_fwd (fwd_idOn I)

theorem expRNonNoRet_seq (hE : Embedding f ex) :
    SEq f (expRNonNoRet (pull ex f)) (expRNonNoRet ex) := by
  intro a
  unfold expRNonNoRet
  refine or_congr Iff.rfl ⟨fun ⟨y, h⟩ =>
    ⟨f y, fwd_comp (f := f) (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I) _ _ h⟩,
    fun ⟨y, h⟩ => ?_⟩
  obtain ⟨c, ⟨d, ⟨hd, hs⟩, hsi⟩, ⟨rfl, hb⟩⟩ := h
  subst hd
  obtain ⟨c', rfl⟩ := image_of_R hE hb.1.2
  exact ⟨c', c', ⟨a, ⟨rfl, hs⟩, hsi⟩, ⟨rfl, hb⟩⟩

theorem dsbOb_fwd (hE : Embedding f ex) : Fwd f (dsbOb (pull ex f)) (dsbOb ex) :=
  fwd_union (fwd_union
      (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I)) Bs)
      (fwd_comp (fwd_comp (fwd_comp (fwd_idOn (expRNonNoRet_seq hE)) Bs) (fwd_idOn I)) Bs))
    (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I)) Bs)

theorem ifbSet_seq : SEq f (ifbSet v (pull ex f)) (ifbSet v ex) :=
  seq_union (seq_union I (seq_ite _ I (seq_diff I I))) (seq_ite _ I I)

theorem ifbOb_fwd (hE : Embedding f ex) : Fwd f (ifbOb v (pull ex f)) (ifbOb v ex) :=
  have ifbPo := fwd_comp (fwd_idOn (ifbSet_seq (v := v) (ex := ex) (f := f))) Bs
  fwd_union
    (fwd_union
      (fwd_union
        (fwd_comp (fwd_comp (fwd_idOn I) (ctrlDep_fwd hE)) ifbPo)
        (fwd_comp (fwd_comp (fwd_idOn I) (pickCtrlDep_fwd hE)) ifbPo))
      (fwd_union
        (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (addrDep_fwd hE)) (fwd_idOn I)) Bs)
          ifbPo)
        (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (pickAddrDep_fwd hE)) (fwd_idOn I))
          Bs) ifbPo)))
    (fwd_union
      (fwd_union
        (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) (pickAddrDep_fwd hE)) tcIb_fwd) ifbPo)
        (fwd_comp (dsbOb_fwd hE) ifbPo))
      (fwd_union
        (fwd_comp (fwd_comp (fwd_idOn I) tcIb_fwd) ifbPo)
        (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) tcBefore_fwd) (fwd_idOn I)) Bs)
          ifbPo)))

theorem dob_fwd (hE : Embedding f ex) : Fwd f (dob v (pull ex f)) (dob v ex) :=
  fwd_union
    (fwd_union
      (fwd_union (fwd_comp (fwd_diff (addrDep_fwd hE) (fun _ _ h => h)) (fwd_idOn I)) (dataDep_fwd hE))
      (fwd_union
        (fwd_comp (ctrlDep_fwd hE) (fwd_idOn I))
        (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_diff (addrDep_fwd hE) (fun _ _ h => h)) (fwd_idOn I)) (fwd_idOn I)) Bs) (fwd_idOn I))))
    (fwd_union
      (fwd_union
        (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_diff (addrDep_fwd hE) (fun _ _ h => h)) (fwd_idOn I)) (fwd_idOn I)) (lmrs_fwd hE)) (fwd_idOn I))
        (fwd_comp (fwd_comp (fwd_comp (dataDep_fwd hE) (fwd_idOn I)) (lmrs_fwd hE)) (fwd_idOn I)))
      (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) tcBefore_fwd) (fwd_idOn I)) Bs)
        (fwd_idOn I)))

theorem intrOb_fwd : Fwd f (intrOb (pull ex f)) (intrOb ex) :=
  fwd_union tcIb_fwd (fwd_comp (fwd_comp (fwd_idOn I) iicoOrderPlus_fwd) (fwd_idOn I))

theorem pob_fwd (hE : Embedding f ex) : Fwd f (pob v (pull ex f)) (pob v ex) :=
  fwd_union
    (fwd_union (fwd_comp (pickAddrDep_fwd hE) (fwd_idOn I)) (pickDataDep_fwd hE))
    (fwd_union (fwd_comp (pickCtrlDep_fwd hE) (fwd_idOn I))
      (fwd_comp (fwd_comp (fwd_comp (pickAddrDep_fwd hE) (fwd_idOn I)) Bs) (fwd_idOn I)))

theorem aob_fwd (hE : Embedding f ex) : Fwd f (aob v (pull ex f)) (aob v ex) :=
  fwd_union (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I))
    (fwd_comp (fwd_comp (fwd_comp (fwd_idOn I) Bs) (lmrs_fwd hE)) (fwd_idOn I))

theorem amoRan_seq (hE : Embedding f ex) :
    SEq f (rRan (rComp (rComp (rIdOn (sInter (sInter (pull ex f).Exp (pull ex f).R) (pull ex f).A))
        (pull ex f).amo) (rIdOn (sInter (sInter (pull ex f).Exp (pull ex f).W) (pull ex f).L))))
      (rRan (rComp (rComp (rIdOn (sInter (sInter ex.Exp ex.R) ex.A)) ex.amo)
        (rIdOn (sInter (sInter ex.Exp ex.W) ex.L)))) := by
  intro a
  refine ⟨fun ⟨x, h⟩ => ⟨f x, fwd_comp (f := f) (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I) _ _ h⟩,
    fun ⟨x, h⟩ => ?_⟩
  obtain ⟨c, ⟨d, ⟨hd, hs⟩, ham⟩, ⟨hc, hw⟩⟩ := h
  subst hd; subst hc
  obtain ⟨x', rfl⟩ := image_of_R hE hs.1.2
  exact ⟨x', a, ⟨x', ⟨rfl, hs⟩, ham⟩, ⟨rfl, hw⟩⟩

theorem bob_fwd (hE : Embedding f ex) : Fwd f (bob (pull ex f)) (bob ex) :=
  fwd_union
    (fwd_union
      (fwd_union (fwd_bar I Bs I I)
        (fwd_union (fwd_bar I Bs I I) (fwd_union (fwd_bar I Bs I I) (fwd_bar I Bs I I))))
      (fwd_union (fwd_bar (expRNonNoRet_seq hE) Bs I I) (fwd_bar I Bs I I)))
    (fwd_union
      (fwd_union (fwd_comp (fwd_comp (fwd_idOn (amoRan_seq hE)) Bs) (fwd_idOn I))
        (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I)))
      (fwd_union (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I))
        (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I))))

theorem poSclOb_fwd : Fwd f (poSclOb v (pull ex f)) (poSclOb v ex) :=
  fwd_union
    (fwd_union (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs Bs)) (fwd_idOn I))
      (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs Bs)) (fwd_idOn I)))
    (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs Bs)) (fwd_idOn I))

theorem scaClass_fwd : Fwd f (pull ex f).scaClass ex.scaClass :=
  fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I)

theorem lobStep_fwd (hE : Embedding f ex) : Fwd f (lobStep v (pull ex f)) (lobStep v ex) :=
  fwd_union
    (fwd_union
      (fwd_union intrOb_fwd poSclOb_fwd)
      (fwd_union (dsbOb_fwd hE) (ifbOb_fwd hE)))
    (fwd_union
      (fwd_union
        (fwd_union lmws_fwd (fwd_comp lmws_fwd scaClass_fwd))
        (fwd_union (dob_fwd hE) (pob_fwd hE)))
      (fwd_union (aob_fwd hE) (bob_fwd hE)))

theorem lob_fwd (hE : Embedding f ex) : Fwd f (lob v (pull ex f)) (lob v ex) :=
  fwd_plus (lobStep_fwd hE)
theorem pickLob_fwd (hE : Embedding f ex) : Fwd f (pickLob v (pull ex f)) (pickLob v ex) :=
  fwd_comp (fwd_comp (pickDep_fwd hE) (lob_fwd hE)) (fwd_idOn I)
theorem localHwReqs_fwd (hE : Embedding f ex) :
    Fwd f (localHwReqs v (pull ex f)) (localHwReqs v ex) :=
  fwd_plus (fwd_union (lob_fwd hE) (pickLob_fwd hE))

/-! ## `aarch64.cat` -/

theorem fr_fwd : Fwd f (pull ex f).fr ex.fr := fwd_comp (fwd_inv Bs) Bs
theorem ca_fwd : Fwd f (pull ex f).ca ex.ca := fwd_union fr_fwd Bs

theorem expHazOb_fwd : Fwd f (expHazOb v (pull ex f)) (expHazOb v ex) :=
  fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_comp (fwd_comp
    (fwd_idOn I) (fwd_inter Bs sameLoc_fwd)) (fwd_idOn I)) (fwd_opt scaClass_fwd)) (fwd_idOn I))
    (fwd_inter ca_fwd Bs)) (fwd_idOn I)) (fwd_opt scaClass_fwd)) (fwd_idOn I)

theorem hwReqs_fwd (hE : Embedding f ex) : Fwd f (hwReqs v (pull ex f)) (hwReqs v ex) :=
  fwd_union (localHwReqs_fwd hE) expHazOb_fwd

theorem obs_fwd : Fwd f (obs (pull ex f)) (obs ex) :=
  fwd_union
    (fwd_comp
      (fwd_union (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs Bs)) (fwd_idOn I))
        (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter ca_fwd Bs)) (fwd_idOn I)))
      (fwd_opt scaClass_fwd))
    (fwd_comp
      (fwd_union (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs Bs)) (fwd_idOn I))
        (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter ca_fwd Bs)) (fwd_idOn I)))
      (fwd_opt scaClass_fwd))

/-- **`ob` transfers along an embedding.** -/
theorem ob_fwd (hE : Embedding f ex) : Fwd f (ob v (pull ex f)) (ob v ex) :=
  fwd_plus (fwd_union (hwReqs_fwd hE) obs_fwd)

theorem poRW_fwd : Fwd f (poRW v (pull ex f)) (poRW v ex) :=
  fwd_union
    (fwd_union
      (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs sameLoc_fwd)) (fwd_idOn I))
      (fwd_comp (fwd_comp (fwd_idOn I) Bs) (fwd_idOn I)))
    (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs sameLoc_fwd)) (fwd_idOn I))

theorem poWM_fwd : Fwd f (poWM v (pull ex f)) (poWM v ex) :=
  fwd_union
    (fwd_union
      (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs sameLoc_fwd)) (fwd_idOn I))
      (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs sameLoc_fwd)) (fwd_idOn I)))
    (fwd_comp (fwd_comp (fwd_idOn I) (fwd_inter Bs sameLoc_fwd)) (fwd_idOn I))

theorem fr_bwd (hE : Embedding f ex) (hwf : ex.WellFormed v) : Bwd f (pull ex f).fr ex.fr := by
  rintro a b ⟨c, hrf, hco⟩
  obtain ⟨c', rfl⟩ := image_of_W hE (hwf.rf_type _ _ hrf).1
  exact ⟨c', hrf, hco⟩

theorem atomicViolations_fwd (hE : Embedding f ex) (hwf : ex.WellFormed v) :
    Fwd f (atomicViolations (pull ex f)) (atomicViolations ex) :=
  fwd_diff (fwd_inter Bs (fwd_comp fr_fwd Bs))
    (bwd_inter (bwd_idOn_r (bwd_idOn_l I Bs) I)
      (bwd_mid (bwd_inter (fr_bwd hE hwf) Bs) I (bwd_inter Bs Bs)
        fun _ hc => image_of_W hE hc.2))

/-- **Consistency transfers to the induced execution.** -/
theorem consistent_pull (hE : Embedding f ex) (hwf : ex.WellFormed v)
    (hc : Cat.Consistent v ex) : Cat.Consistent v (pull ex f) where
  external := fun a h => hc.external (f a) (ob_fwd hE a a h)
  coRW := fun a h => hc.coRW (f a) (fwd_comp (f := f) (poRW_fwd (v := v)) Bs a a h)
  coWM := fun a h => hc.coWM (f a) (fwd_comp (f := f) (poWM_fwd (v := v)) ca_fwd a a h)
  atomic := fun a b h => hc.atomic (f a) (f b) (atomicViolations_fwd hE hwf a b h)

end IsaWitness.Std.MemModel.CatEmbed
