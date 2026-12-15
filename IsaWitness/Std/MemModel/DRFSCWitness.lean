/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Check
public import IsaWitness.Std.MemModel.DRFSC
public import IsaWitness.Std.MemModel.Litmus

/-!
# T2 Non-Vacuity Witnesses (`DRFSCWitness`)

Concrete kernel-checked (`decide`, zero `sorry`, zero `native_decide`) witnesses
demonstrating non-vacuity and sharpness of `DRFSC.drf_sc` and `DRFSC.local_drf`:

1. **Witness 1 (`mpRelAcqOk`)**: 4-event `MP+rel-acq` (`T0: W(x,1); W_L(y,1)`,
   `T1: R_A(y,1); R(x,1)`). Satisfies `MultiPEExec`, `WellFormed`,
   `Cat.Consistent`, and `DataRaceFree` (all by `decide`); `DRFSC.drf_sc`
   applies to conclude `SequentiallyConsistent`.
2. **Witness 2 (`mpNoBarrier`)**: 5-event `MP` without barriers (`IW(x,0)`,
   `T0: W(x,1); W(y,1)`, `T1: R(y,1); R(x,0)`). Satisfies `MultiPEExec`,
   `WellFormed`, and `Cat.Consistent` (all by `decide`), while `¬ DataRaceFree`
   and `¬ SequentiallyConsistent`.
3. **Witness 3 (`local_drf` with nonempty `P`)**: on `mpLocalDrf` (6-event
   `MP+rel-acq` on `x, y` plus racy writes to `z`), `locX` is nonempty,
   `MultiPEExec`, `WellFormed`, `Cat.Consistent`, and `DataRaceFreeAt` hold (all
   by `decide`) so `DRFSC.local_drf` applies, while global `¬ DataRaceFree`.
-/
namespace IsaWitness.Std.MemModel.DRFSCWitness

set_option autoImplicit false
@[expose] public section

open Litmus

def addrZ : Addr := 0x1010#64

/-! ## Decidable checkers for `MultiPEExec`, `WellFormed`, and `DataRaceFreeAt` -/

private def checkInt {n : Nat} (ex : FinExec n) (a b : Fin n) : Bool :=
  (ex.ev a).tid.isSome && (ex.ev a).tid == (ex.ev b).tid

private def checkLoc {n : Nat} (v : Variant) (ex : FinExec n) (a b : Fin n) : Bool :=
  if v.mixed then Event.overlapsLoc (ex.ev a) (ex.ev b)
  else Event.sameExactLoc (ex.ev a) (ex.ev b)

private def checkMultiPE {n : Nat} (ex : FinExec n) : Bool :=
  let all := List.finRange n
  (all.all fun a => all.all fun b => !(ex.po.get a b) || checkInt ex a b) &&
  (all.all fun a => !(ex.po.get a a)) &&
  (all.all fun a => all.all fun b => all.all fun c =>
    !(ex.po.get a b && ex.po.get b c) || ex.po.get a c) &&
  (all.all fun a => all.all fun b =>
    !(checkInt ex a b && (ex.ev a).isExplicit && (ex.ev a).isM &&
      (ex.ev b).isExplicit && (ex.ev b).isM && a != b) ||
      (ex.po.get a b || ex.po.get b a)) &&
  (all.all fun a => all.all fun b => !(ex.co.get a b) || (ex.ev b).tid.isSome) &&
  (all.all fun r => !((ex.ev r).isR) || (ex.ev r).tid.isSome) &&
  (all.all fun a => !((ex.ev a).isM) || (ex.ev a).isExplicit) &&
  (all.all fun a => !((ex.ev a).isTag)) &&
  (all.all fun r => !((ex.ev r).isR) || all.any fun w => ex.rf.get w r) &&
  (all.all fun w => all.all fun r => !(ex.rf.get w r) || ((ex.ev w).val == (ex.ev r).val))

private def checkWellFormed {n : Nat} (v : Variant) (ex : FinExec n) : Bool :=
  let all := List.finRange n
  (all.all fun w => all.all fun r =>
    !(ex.rf.get w r) || ((ex.ev w).isW && (ex.ev r).isR && checkLoc v ex w r)) &&
  (all.all fun w1 => all.all fun w2 => all.all fun r =>
    !(ex.rf.get w1 r && ex.rf.get w2 r) || (w1 == w2)) &&
  (all.all fun w1 => all.all fun w2 =>
    !(ex.co.get w1 w2) || ((ex.ev w1).isW && (ex.ev w2).isW && checkLoc v ex w1 w2)) &&
  (all.all fun w => !(ex.co.get w w)) &&
  (all.all fun a => all.all fun b => all.all fun c =>
    !(ex.co.get a b && ex.co.get b c) || ex.co.get a c) &&
  (all.all fun w1 => all.all fun w2 =>
    !((ex.ev w1).isW && (ex.ev w2).isW && checkLoc v ex w1 w2 && w1 != w2) ||
      (ex.co.get w1 w2 || ex.co.get w2 w1)) &&
  (all.all fun r => all.all fun w =>
    !(ex.rmw.get r w) || ((ex.ev r).isR && (ex.ev w).isW && ex.po.get r w && checkLoc v ex r w))

private def checkPoExpM {n : Nat} (ex : FinExec n) : BRel n :=
  BRel.ofFn fun a b =>
    (ex.ev a).isExplicit && (ex.ev a).isM &&
    (ex.ev b).isExplicit && (ex.ev b).isM && ex.po.get a b

private def checkSyncEdge {n : Nat} (ex : FinExec n) : BRel n :=
  BRel.ofFn fun w r =>
    (ex.ev w).isExplicit && (ex.ev w).isW && (ex.ev w).isRelease &&
    (ex.ev r).isExplicit && (ex.ev r).isR &&
    ((ex.ev r).isAcquire || (ex.ev r).isAcquirePC) &&
    ex.rf.get w r && !(checkInt ex w r)

private def checkHb {n : Nat} (ex : FinExec n) : BRel n :=
  brPlus (brUnion (checkPoExpM ex) (checkSyncEdge ex))

private def checkDrfAt {n : Nat} (v : Variant) (ex : FinExec n) (p : Fin n → Bool) : Bool :=
  let hbR := checkHb ex
  let all := List.finRange n
  all.all fun a => all.all fun b =>
    !(p a && p b && (ex.ev a).tid.isSome && (ex.ev b).tid.isSome &&
      (ex.ev a).isExplicit && (ex.ev a).isM &&
      (ex.ev b).isExplicit && (ex.ev b).isM &&
      a != b && checkLoc v ex a b && ((ex.ev a).isW || (ex.ev b).isW) &&
      !(checkInt ex a b)) ||
    (hbR.get a b || hbR.get b a)

/-! ## Soundness of the decidable checkers -/

private theorem all_finRange_imp {n : Nat} {f : Fin n → Bool}
    (h : (List.finRange n).all f = true) (a : Fin n) : f a = true := by
  rw [List.all_eq_true] at h
  exact h a (List.mem_finRange a)

private theorem checkInt_iff {n : Nat} (ex : FinExec n) (a b : Fin n) :
    checkInt ex a b = true ↔ ex.toCandidateExec.intRel a b := by
  simp [checkInt, CandidateExec.intRel, FinExec.toCandidateExec]

private theorem checkLoc_iff {n : Nat} (v : Variant) (ex : FinExec n) (a b : Fin n) :
    checkLoc v ex a b = true ↔ ex.toCandidateExec.locRel v a b := by
  simp only [checkLoc, CandidateExec.locRel, FinExec.toCandidateExec]
  cases v.mixed <;> simp

private theorem multiPE_of_check {n : Nat} (v : Variant) (ex : FinExec n)
    (hm : v.mixed = false) (hc : checkMultiPE ex = true) :
    DRFSC.MultiPEExec v ex.toCandidateExec := by
  simp only [checkMultiPE, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  refine
    { po_int := fun a b hpo => ?_
    , po_irrefl := fun a hpo => ?_
    , po_trans := fun a b c hab hbc => ?_
    , po_total_int := fun a b hint hea hma heb hmb hne => ?_
    , init_co_min := fun a b hco => ?_
    , read_pe := fun r hr => ?_
    , all_exp_m := fun a hm' => ?_
    , no_tag := fun a ht => ?_
    , locRel_trans := fun a b c h1' h2' => DRFSC.locRel_trans_nonMixed v _ hm h1' h2'
    , rf_total := fun r hr => ?_
    , rf_val := fun w r hrf => ?_ }
  · have h := all_finRange_imp (all_finRange_imp h1 a) b
    have hpo' : ex.po.get a b = true := hpo
    simp only [hpo', Bool.not_true, Bool.false_or] at h
    exact (checkInt_iff ex a b).mp h
  · have h := all_finRange_imp h2 a
    have hpo' : ex.po.get a a = true := hpo
    simp [hpo'] at h
  · have h := all_finRange_imp (all_finRange_imp (all_finRange_imp h3 a) b) c
    have hab' : ex.po.get a b = true := hab
    have hbc' : ex.po.get b c = true := hbc
    simp only [hab', hbc', Bool.and_self, Bool.not_true, Bool.false_or] at h
    exact h
  · have h := all_finRange_imp (all_finRange_imp h4 a) b
    have hint' := (checkInt_iff ex a b).mpr hint
    have hne' : (a != b) = true := by simp [hne]
    have hea' : (ex.ev a).isExplicit = true := hea
    have hma' : (ex.ev a).isM = true := hma
    have heb' : (ex.ev b).isExplicit = true := heb
    have hmb' : (ex.ev b).isM = true := hmb
    simp only [hint', hea', hma', heb', hmb', hne', Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.or_eq_true] at h
    exact h
  · have h := all_finRange_imp (all_finRange_imp h5 a) b
    have hco' : ex.co.get a b = true := hco
    simp only [hco', Bool.not_true, Bool.false_or] at h
    exact h
  · have h := all_finRange_imp h6 r
    have hr' : (ex.ev r).isR = true := hr
    simp only [hr', Bool.not_true, Bool.false_or] at h
    exact h
  · have h := all_finRange_imp h7 a
    have hm'' : (ex.ev a).isM = true := hm'
    simp only [hm'', Bool.not_true, Bool.false_or] at h
    exact h
  · have h := all_finRange_imp h8 a
    have ht' : (ex.ev a).isTag = true := ht
    simp [ht'] at h
  · have h := all_finRange_imp h9 r
    have hr' : (ex.ev r).isR = true := hr
    simp only [hr', Bool.not_true, Bool.false_or, List.any_eq_true] at h
    rcases h with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · have h := all_finRange_imp (all_finRange_imp h10 w) r
    have hrf' : ex.rf.get w r = true := hrf
    simp only [hrf', Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h

private theorem wellFormed_of_check {n : Nat} (v : Variant) (ex : FinExec n)
    (hc : checkWellFormed v ex = true) :
    ex.toCandidateExec.WellFormed v := by
  simp only [checkWellFormed, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine
    { rf_type := fun w r hrf => ?_
    , rf_func := fun w1 w2 r hr1 hr2 => ?_
    , co_loc := fun w1 w2 hco => ?_
    , co_irrefl := fun w hco => ?_
    , co_trans := fun a b c hab hbc => ?_
    , co_total_same_loc := fun w1 w2 hw1 hw2 hloc hne => ?_
    , rmw_type := fun r w hrmw => ?_ }
  · have h := all_finRange_imp (all_finRange_imp h1 w) r
    have hrf' : ex.rf.get w r = true := hrf
    simp only [hrf', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, (checkLoc_iff v ex w r).mp h.2⟩
  · have h := all_finRange_imp (all_finRange_imp (all_finRange_imp h2 w1) w2) r
    have hr1' : ex.rf.get w1 r = true := hr1
    have hr2' : ex.rf.get w2 r = true := hr2
    simp only [hr1', hr2', Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h
  · have h := all_finRange_imp (all_finRange_imp h3 w1) w2
    have hco' : ex.co.get w1 w2 = true := hco
    simp only [hco', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact ⟨h.1.1, h.1.2, (checkLoc_iff v ex w1 w2).mp h.2⟩
  · have h := all_finRange_imp h4 w
    have hco' : ex.co.get w w = true := hco
    simp [hco'] at h
  · have h := all_finRange_imp (all_finRange_imp (all_finRange_imp h5 a) b) c
    have hab' : ex.co.get a b = true := hab
    have hbc' : ex.co.get b c = true := hbc
    simp only [hab', hbc', Bool.and_self, Bool.not_true, Bool.false_or] at h
    exact h
  · have h := all_finRange_imp (all_finRange_imp h6 w1) w2
    have hloc' := (checkLoc_iff v ex w1 w2).mpr hloc
    have hne' : (w1 != w2) = true := by simp [hne]
    have hw1' : (ex.ev w1).isW = true := hw1
    have hw2' : (ex.ev w2).isW = true := hw2
    simp only [hw1', hw2', hloc', hne', Bool.and_self, Bool.not_true,
      Bool.false_or, Bool.or_eq_true] at h
    exact h
  · have h := all_finRange_imp (all_finRange_imp h7 r) w
    have hrmw' : ex.rmw.get r w = true := hrmw
    simp only [hrmw', Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, (checkLoc_iff v ex r w).mp h.2⟩

private theorem checkHb_sound {n : Nat} (ex : FinExec n) {a b : Fin n}
    (h : (checkHb ex).get a b = true) :
    DRFSC.hb ex.toCandidateExec a b := by
  have hrel : toRel (checkHb ex) a b := h
  unfold checkHb at hrel
  rw [brPlus_eq] at hrel
  refine TransGen.mono ?_ hrel
  intro x y hxy
  rw [brUnion_eq] at hxy
  rcases hxy with hpo | hsync
  · left
    simp only [toRel, checkPoExpM, BRel.get_ofFn, Bool.and_eq_true] at hpo
    exact ⟨hpo.1.1.1.1, hpo.1.1.1.2, hpo.1.1.2, hpo.1.2, hpo.2⟩
  · right
    simp only [toRel, checkSyncEdge, BRel.get_ofFn, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hsync
    refine ⟨hsync.1.1.1.1.1.1.1, hsync.1.1.1.1.1.1.2, hsync.1.1.1.1.1.2,
      hsync.1.1.1.1.2, hsync.1.1.1.2, hsync.1.1.2, hsync.1.2, ?_⟩
    intro hint
    have hci := (checkInt_iff ex x y).mpr hint
    rw [hsync.2] at hci
    exact Bool.noConfusion hci

private theorem drfAt_of_check {n : Nat} (v : Variant) (ex : FinExec n) (p : Fin n → Bool)
    (hmp : DRFSC.MultiPEExec v ex.toCandidateExec)
    (hc : checkDrfAt v ex p = true) :
    DRFSC.DataRaceFreeAt v ex.toCandidateExec (fun e => p e = true) := by
  intro a b hpa hpb hpea hpeb hconf hext
  rcases hconf with ⟨hea, hma, heb, hmb, hne, hsame, hw⟩
  have hloc : ex.toCandidateExec.locRel v a b := by
    rcases hsame with ⟨y, ⟨x, ⟨hx, _⟩, hlr⟩, ⟨hy, _⟩⟩ | ⟨y, ⟨x, ⟨hx, htx⟩, _⟩, _⟩
    · subst x; subst y; exact hlr
    · subst x; exact False.elim (hmp.no_tag a htx.1)
  have h := all_finRange_imp (all_finRange_imp hc a) b
  have hloc' := (checkLoc_iff v ex a b).mpr hloc
  have hne' : (a != b) = true := by simp [hne]
  have hw' : ((ex.ev a).isW || (ex.ev b).isW) = true := by
    simp only [Bool.or_eq_true]
    exact hw
  have hnotint : checkInt ex a b = false := by
    cases hci : checkInt ex a b
    · rfl
    · exact False.elim (hext ((checkInt_iff ex a b).mp hci))
  have hpea' : (ex.ev a).tid.isSome = true := hpea
  have hpeb' : (ex.ev b).tid.isSome = true := hpeb
  have hea' : (ex.ev a).isExplicit = true := hea
  have hma' : (ex.ev a).isM = true := hma
  have heb' : (ex.ev b).isExplicit = true := heb
  have hmb' : (ex.ev b).isM = true := hmb
  simp only [hpa, hpb, hpea', hpeb', hea', hma', heb', hmb', hne', hloc', hw', hnotint,
    Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with hab | hba
  · exact Or.inl (checkHb_sound ex hab)
  · exact Or.inr (checkHb_sound ex hba)

/-! ## Witness 1: `MP+rel-acq` (DataRaceFree holds, `drf_sc` applies) -/

/-- 4-event `MP+rel-acq`: `0=T0:W(x,1)`, `1=T0:W_L(y,1)`, `2=T1:R_A(y,1)`, `3=T1:R(x,1)`. -/
def mpRelAcqOk : FinExec 4 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkW 0 addrX 1#64 0
      | 1 => mkW 0 addrY 1#64 1 (rel := true)
      | 2 => mkR 1 addrY 1#64 0 (acq := true)
      | _ => mkR 1 addrX 1#64 1)
    [(0, 1), (2, 3)]
    [(1, 2), (0, 3)]
    []

theorem mpRelAcqOk_multiPE :
    DRFSC.MultiPEExec Variant.el0Default mpRelAcqOk.toCandidateExec :=
  multiPE_of_check Variant.el0Default mpRelAcqOk rfl (by decide)

theorem mpRelAcqOk_wellFormed :
    mpRelAcqOk.toCandidateExec.WellFormed Variant.el0Default :=
  wellFormed_of_check Variant.el0Default mpRelAcqOk (by decide)

theorem mpRelAcqOk_consistent :
    Cat.Consistent Variant.el0Default mpRelAcqOk.toCandidateExec :=
  Check.checkConsistent_sound Variant.el0Default mpRelAcqOk (by decide)

theorem mpRelAcqOk_drf :
    DRFSC.DataRaceFree Variant.el0Default mpRelAcqOk.toCandidateExec := by
  have h := drfAt_of_check Variant.el0Default mpRelAcqOk (fun _ => true)
    mpRelAcqOk_multiPE (by decide)
  exact fun a b _ _ hpa hpb hc he => h a b rfl rfl hpa hpb hc he

/-- Witness 1 conclusion: `DRFSC.drf_sc` applies to `mpRelAcqOk`. -/
theorem mpRelAcqOk_sc :
    DRFSC.SequentiallyConsistent mpRelAcqOk.toCandidateExec :=
  DRFSC.drf_sc Variant.el0Default mpRelAcqOk.toCandidateExec
    mpRelAcqOk_multiPE mpRelAcqOk_wellFormed mpRelAcqOk_consistent mpRelAcqOk_drf

/-! ## Witness 2: `MP` without barriers (DataRaceFree fails, NOT SC) -/

/-- 5-event `MP` without barriers: `0=IW(x,0)`, `1=T0:W(x,1)`, `2=T0:W(y,1)`,
    `3=T1:R(y,1)`, `4=T1:R(x,0)`. -/
def mpNoBarrier : FinExec 5 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkInitW addrX
      | 1 => mkW 0 addrX 1#64 0
      | 2 => mkW 0 addrY 1#64 1
      | 3 => mkR 1 addrY 1#64 0
      | _ => mkR 1 addrX 0#64 1)
    [(1, 2), (3, 4)]
    [(2, 3), (0, 4)]
    [(0, 1)]

theorem mpNoBarrier_multiPE :
    DRFSC.MultiPEExec Variant.el0Default mpNoBarrier.toCandidateExec :=
  multiPE_of_check Variant.el0Default mpNoBarrier rfl (by decide)

theorem mpNoBarrier_wellFormed :
    mpNoBarrier.toCandidateExec.WellFormed Variant.el0Default :=
  wellFormed_of_check Variant.el0Default mpNoBarrier (by decide)

theorem mpNoBarrier_consistent :
    Cat.Consistent Variant.el0Default mpNoBarrier.toCandidateExec :=
  Check.checkConsistent_sound Variant.el0Default mpNoBarrier (by decide)

private theorem mpNoBarrier_no_sync (w r : Fin 5) :
    ¬ DRFSC.syncEdge mpNoBarrier.toCandidateExec w r := by
  intro h
  have hL : (mpNoBarrier.ev w).isRelease = true := h.2.2.1
  have hall : (List.finRange 5).all (fun e => !((mpNoBarrier.ev e).isRelease)) = true :=
    by decide
  have hw := all_finRange_imp hall w
  simp [hL] at hw

private theorem mpNoBarrier_hb_int {a b : Fin 5}
    (h : DRFSC.hb mpNoBarrier.toCandidateExec a b) :
    mpNoBarrier.toCandidateExec.intRel a b := by
  induction h with
  | single hs =>
    rcases hs with hpo | hsync
    · exact mpNoBarrier_multiPE.po_int _ _ hpo.2.2.2.2
    · exact False.elim (mpNoBarrier_no_sync _ _ hsync)
  | tail _ hs ih =>
    rcases hs with hpo | hsync
    · have h2 := mpNoBarrier_multiPE.po_int _ _ hpo.2.2.2.2
      exact ⟨ih.1, ih.2.trans h2.2⟩
    · exact False.elim (mpNoBarrier_no_sync _ _ hsync)

/-- Witness 2a: `mpNoBarrier` is NOT data-race-free (`W(y)` and `R(y)` race). -/
theorem mpNoBarrier_not_drf :
    ¬ DRFSC.DataRaceFree Variant.el0Default mpNoBarrier.toCandidateExec := by
  intro hdrf
  have hloc : Cat.sameLoc Variant.el0Default mpNoBarrier.toCandidateExec
      ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    left
    refine ⟨⟨3, by decide⟩, ⟨⟨2, by decide⟩, ⟨rfl, ⟨Or.inl (Or.inl (by rfl)), ?_⟩⟩, by rfl⟩,
      ⟨rfl, ⟨Or.inl (Or.inl (by rfl)), ?_⟩⟩⟩
    · intro h; exact Bool.noConfusion h.1
    · intro h; exact Bool.noConfusion h.1
  have hconf : DRFSC.Conflicting Variant.el0Default mpNoBarrier.toCandidateExec
      ⟨2, by decide⟩ ⟨3, by decide⟩ :=
    ⟨by rfl, by rfl, by rfl, by rfl, by decide, hloc, Or.inl (by rfl)⟩
  have hext : mpNoBarrier.toCandidateExec.extRel ⟨2, by decide⟩ ⟨3, by decide⟩ := by
    intro h; exact Nat.noConfusion (Option.some.inj h.2)
  rcases hdrf ⟨2, by decide⟩ ⟨3, by decide⟩ trivial trivial (by rfl) (by rfl)
    hconf hext with h23 | h32
  · exact Nat.noConfusion (Option.some.inj (mpNoBarrier_hb_int h23).2)
  · exact Nat.noConfusion (Option.some.inj (mpNoBarrier_hb_int h32).2)

/-- Witness 2b: `mpNoBarrier` is NOT sequentially consistent (`1 -> 2 -> 3 -> 4 -> 1`). -/
theorem mpNoBarrier_not_sc :
    ¬ DRFSC.SequentiallyConsistent mpNoBarrier.toCandidateExec := by
  intro hsc
  have s12 : DRFSC.scStep mpNoBarrier.toCandidateExec ⟨1, by decide⟩ ⟨2, by decide⟩ :=
    Or.inl ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩
  have s23 : DRFSC.scStep mpNoBarrier.toCandidateExec ⟨2, by decide⟩ ⟨3, by decide⟩ :=
    Or.inr (Or.inl (by rfl))
  have s34 : DRFSC.scStep mpNoBarrier.toCandidateExec ⟨3, by decide⟩ ⟨4, by decide⟩ :=
    Or.inl ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩
  have s41 : DRFSC.scStep mpNoBarrier.toCandidateExec ⟨4, by decide⟩ ⟨1, by decide⟩ :=
    Or.inr (Or.inr (Or.inr ⟨⟨0, by decide⟩, by rfl, by rfl⟩))
  exact hsc.1 ⟨1, by decide⟩ (TransGen.tail (TransGen.tail (TransGen.tail
    (TransGen.single s12) s23) s34) s41)

/-! ## Witness 3: `local_drf` with nonempty `P` (where global `DataRaceFree` fails) -/

/-- 6-event execution: `MP+rel-acq` on `x, y` (`0..3`) plus racy writes to `z` (`4, 5`). -/
def mpLocalDrf : FinExec 6 :=
  emptyExec
    (fun i => match i.val with
      | 0 => mkW 0 addrX 1#64 0
      | 1 => mkW 0 addrY 1#64 1 (rel := true)
      | 2 => mkR 1 addrY 1#64 0 (acq := true)
      | 3 => mkR 1 addrX 1#64 1
      | 4 => mkW 0 addrZ 1#64 2
      | _ => mkW 1 addrZ 2#64 2)
    [(0, 1), (0, 4), (1, 4), (2, 3), (2, 5), (3, 5)]
    [(1, 2), (0, 3)]
    [(4, 5)]

/-- Nonempty boolean predicate selecting accesses to location `addrX`. -/
def isLocX (e : Fin 6) : Bool := (mpLocalDrf.ev e).loc == some addrX

/-- Nonempty predicate `P` for `DRFSC.local_drf`. -/
def locX (e : Fin 6) : Prop := isLocX e = true

theorem locX_nonempty : ∃ e : Fin 6, locX e := ⟨⟨0, by decide⟩, by rfl⟩

theorem mpLocalDrf_multiPE :
    DRFSC.MultiPEExec Variant.el0Default mpLocalDrf.toCandidateExec :=
  multiPE_of_check Variant.el0Default mpLocalDrf rfl (by decide)

theorem mpLocalDrf_wellFormed :
    mpLocalDrf.toCandidateExec.WellFormed Variant.el0Default :=
  wellFormed_of_check Variant.el0Default mpLocalDrf (by decide)

theorem mpLocalDrf_consistent :
    Cat.Consistent Variant.el0Default mpLocalDrf.toCandidateExec :=
  Check.checkConsistent_sound Variant.el0Default mpLocalDrf (by decide)

theorem mpLocalDrf_drfAt_locX :
    DRFSC.DataRaceFreeAt Variant.el0Default mpLocalDrf.toCandidateExec locX :=
  drfAt_of_check Variant.el0Default mpLocalDrf isLocX mpLocalDrf_multiPE (by decide)

/-- Witness 3 conclusion: `DRFSC.local_drf` applies on nonempty `locX`. -/
theorem mpLocalDrf_local_drf :
    (∀ w r, locX w → locX r → mpLocalDrf.toCandidateExec.rf w r →
      DRFSC.hbInit mpLocalDrf.toCandidateExec w r) ∧
    (∀ w₁ w₂, locX w₁ → locX w₂ → mpLocalDrf.toCandidateExec.co w₁ w₂ →
      DRFSC.hbInit mpLocalDrf.toCandidateExec w₁ w₂) ∧
    (∀ r w, locX r → locX w → mpLocalDrf.toCandidateExec.fr r w →
      DRFSC.hbInit mpLocalDrf.toCandidateExec r w) :=
  DRFSC.local_drf Variant.el0Default mpLocalDrf.toCandidateExec
    mpLocalDrf_multiPE mpLocalDrf_wellFormed mpLocalDrf_consistent mpLocalDrf_drfAt_locX

end
end IsaWitness.Std.MemModel.DRFSCWitness
